import BoxBound

/-! Direct statement in terms of the layers of an expansion. Input layers and
output labels are numbered from one. Copy and coordinate indices start at zero. -/
open Finset
namespace GoodBox

abbrev Copy (k : ℕ) := Fin (2^(k-1))
abbrev Labels (k : ℕ) := ℕ → Copy k → Off k

structure Strip (k m : ℕ) (a : Off k) (f : Labels k) : Prop where
  range : ∀ s, 1 ≤ s → s ≤ 2*m → ∀ j i, 1 ≤ f s j i ∧ f s j i ≤ 2*a i
  boundary : ∀ s, s = 1 ∨ s = 2*m → ∀ j, ∃ i, f s j i = 1 ∨ f s j i = 2*a i
  serve : ∀ s t, 1 ≤ s → s ≤ 2*m → 1 ≤ t → t ≤ 2*m →
    s ≤ t+1 → t ≤ s+1 → ∀ j l, (s ≠ t ∨ j ≠ l) → ∃ i, Near (f s j i) (f t l i)

def oddBit (s : ℕ) : Bool := decide (s % 2 = 1)
def parity {k : ℕ} (x : Off k) : Word k := fun i ↦ oddBit (x i)
def depth {k : ℕ} (a x : Off k) : Off k :=
  fun i ↦ if oddBit (x i) then x i else 2*a i+1-x i

variable {k m : ℕ} {a : Off k} {f : Labels k} {s t : ℕ} {j l : Copy k}

theorem oddBit_ne {x y : ℕ} (h : Near x y) : oddBit x ≠ oddBit y := by
  unfold Near at h
  simp only [oddBit, ne_eq, decide_eq_decide]
  omega

theorem oddBit_two (x : ℕ) : oddBit x = oddBit (x+2) := by
  simp only [oddBit, decide_eq_decide]
  omega

theorem depth_in_range (x : Off k) (i : Fin k)
    (h : 1 ≤ x i ∧ x i ≤ 2*a i) : 1 ≤ depth a x i ∧ depth a x i ≤ 2*a i := by
  unfold depth
  split <;> omega

theorem depth_mark (x : Off k) (i : Fin k)
    (h : x i = 1 ∨ x i = 2*a i) : depth a x i = 1 := by
  simp only [depth,oddBit,decide_eq_true_eq]
  split <;> omega

theorem depth_near (x y : Off k) (i : Fin k) (hx : 1 ≤ x i ∧ x i ≤ 2*a i)
    (hy : 1 ≤ y i ∧ y i ≤ 2*a i) (h : Near (x i) (y i)) :
    depth a x i + depth a y i = 2*a i ∨ depth a x i + depth a y i = 2*a i+2 := by
  unfold Near at h
  simp only [depth,oddBit,decide_eq_true_eq]
  split <;> split <;> omega

theorem parity_unique (H : Strip k m a f) (hs : 1 ≤ s ∧ s ≤ 2*m)
    (ht : 1 ≤ t ∧ t ≤ 2*m) (h1 : s ≤ t+1) (h2 : t ≤ s+1)
    (hp : parity (f s j) = parity (f t l)) : s = t ∧ j = l := by
  by_contra hn
  have hd : s ≠ t ∨ j ≠ l := by tauto
  obtain ⟨i,hi⟩ := H.serve s t hs.1 hs.2 ht.1 ht.2 h1 h2 j l hd
  exact oddBit_ne hi (congrFun hp i)

theorem parity_exists (H : Strip k m a f) (hk : 1 ≤ k)
    (ht : Valid m t) (p : Word k) :
    ∃ v j, (v = t ∨ v = t+1) ∧ parity (f v j) = p := by
  let N := fun b : Bool ↦ if b then t+1 else t
  have hn (b : Bool) : N b = t ∨ N b = t+1 := by cases b <;> simp [N]
  let g := fun x : Bool × Copy k ↦ parity (f (N x.1) x.2)
  have hi : Function.Injective g := by
    rintro ⟨b,j⟩ ⟨c,l⟩ he
    have hb := hn b
    have hc := hn c
    unfold Valid at ht
    have hx := parity_unique (s := N b) (t := N c) (j := j) (l := l) H
      ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by omega) (by omega) he
    have hbc : b = c := by
      have := hx.1
      cases b <;> cases c <;> simp [N] at this ⊢
    exact Prod.ext hbc hx.2
  have hc : Fintype.card (Bool × Copy k) = Fintype.card (Word k) := by
    rw [card_word, Fintype.card_prod, Fintype.card_bool]
    unfold Copy
    rw [Fintype.card_fin, ← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
  obtain ⟨⟨b,j⟩,h⟩ := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hi,hc⟩).2 p
  exact ⟨N b,j,hn b,h⟩

end GoodBox
