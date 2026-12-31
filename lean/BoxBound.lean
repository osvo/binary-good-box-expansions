import BoxCross

/-! A uniform additive bound for two half-strips sharing the central window. -/
open Finset
namespace GoodBox

def countGoal (k : ℕ) := 2^k * budget k k + 1
def top (k : ℕ) := 2 * buffer k * countGoal k
def gain (k : ℕ) := top k + buffer k

variable {k m : ℕ} {a : Off k}

def level {k : ℕ} (j : Fin (countGoal k)) : ℕ := 2 * buffer k * j.val

theorem level_le (j : Fin (countGoal k)) : level j + buffer k ≤ top k := by
  have h := Nat.mul_le_mul_left (2 * buffer k) (show j.val + 1 ≤ countGoal k by omega)
  rw [Nat.mul_succ] at h
  unfold level top
  omega

theorem level_gap {j l : Fin (countGoal k)} (h : j < l) :
    level j + buffer k + buffer k ≤ level l := by
  have hh := Nat.mul_le_mul_left (2 * buffer k) (show j.val+1 ≤ l.val by omega)
  rw [Nat.mul_succ] at hh
  unfold level
  omega

theorem contradiction_front (D : Front k m a) (hm : 1 ≤ m)
    (ha : ∀ i, m + gain k ≤ a i) (h : Deep D m (top k)) : False := by
  have he (j : Fin (countGoal k)) :
      ∃ B, B.lo = level j ∧ B.hi = level j + buffer k ∧ Rise D B :=
    build_rise hm (depth_mono h (level_le j)) le_rfl
  let f := fun j ↦ (he j).choose
  have hlo (j) : (f j).lo = level j := (he j).choose_spec.1
  have hhi (j) : (f j).hi = level j + buffer k := (he j).choose_spec.2.1
  have hr (j) : Rise D (f j) := (he j).choose_spec.2.2
  have hu (j) (i : Fin k) : m + (f j).hi + buffer k ≤ a i := by
    rw [hhi]
    have := ha i
    unfold gain at this
    have := level_le j
    omega
  have hf : Ordered f k m := by
    refine ⟨fun j ↦ (hr j).1,?_⟩
    intro j l hj
    apply rises_ordered (hr j) (hr l) _ (hu l)
    rw [hhi,hlo]
    exact level_gap hj
  let R := fun w B ↦ Mixed (face D w) B univ (fixed k)
  have hc : ∀ j, ∃ w, R w (f j) := fun j ↦ rise_mixed (hr j) (hu j)
  have hb : ∀ (w : Word k) {l : ℕ} (g : Fin l → Panel), Ordered g k m →
      (∀ j, R w (g j)) → l ≤ budget k k := by
    intro w l g hg hg'
    exact count_mixed (F := face D w) (a := fixed k) (S := univ) k
      (by rw [card_fin]) hg hg'
  have bad := cover_count hf R hc _ hb
  rw [card_word,countGoal] at bad
  omega

theorem front_bound (D E : Front k m a) (hm : 1 ≤ m)
    (mid : D.d m = E.d m) (hs : ∀ p, D.side p ≠ E.side p) :
    ∃ i, a i ≤ m + gain k := by
  by_contra hn
  have ha (i : Fin k) : m + gain k ≤ a i := by
    by_contra hh
    exact hn ⟨i,(lt_of_not_ge hh).le⟩
  obtain ⟨p,hp⟩ := depth_middle (l := top k) D hm
    (fun i ↦ by rw [Nat.add_assoc]; exact ha i)
  by_cases hh : D.side p = true
  · exact contradiction_front D hm ha ⟨p,hh,hp⟩
  · have hh' : E.side p = true := bit_complement (hs p).symm (Ne.symm hh)
    rw [mid] at hp
    exact contradiction_front E hm ha ⟨p,hh',hp⟩

end GoodBox
