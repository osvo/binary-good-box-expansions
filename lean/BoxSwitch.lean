import BoxPanel

/-! A change between opposite answers while only one cut is moved. -/
open Finset
namespace GoodBox

variable {k m : ℕ} {F : Frame k m} {B : Panel} {S : Finset (Fin k)}
  {a p q : Word k} {t v : ℕ} {r u : Off k}

theorem splice_winners (h : Rigid F B S) (x : Hit F B S a t r p)
    (y : Hit F B S a t u q) (hd : F.side p ≠ F.side q)
    {i : Fin k} (hi : i ∈ S) (hn : Near (F.z t p i) (F.z t q i)) :
    Hit F B S a t (Function.update r i (u i)) q := by
  let v := Function.update r i (u i)
  have hi' : Inside B v := by
    intro j
    by_cases hj : j = i
    · subst j; simpa [v] using y.bounds i
    · simpa [v, hj] using x.bounds j
  have hc : Clean F t v := by
    intro j
    by_cases hj : j = i
    · subst j; simpa [v] using y.clean i
    · simpa [v, hj] using x.clean j
  obtain ⟨w, hw, _⟩ := unique_winner F S a x.valid hc
  have z : Hit F B S a t v w := ⟨x.time, x.valid, hi', hc, hw⟩
  have mx : Mixed F B S a := ⟨t,r,p,t,u,q,x,y,hd⟩
  have ha : F.side w ≠ F.side p := by
    intro he
    have hp := patterns_same h mx z x he
    have hq : Accept F S a t v q i := by simpa [Accept, v] using y.win i
    have hh := z.win i
    rw [hp] at hh
    exact ((opposite F S a hc p q i (patterns_differ h x y hd hi) hn).mp hh) hq
  have eq := patterns_same h mx z y (bit_complement ha hd.symm)
  exact eq ▸ z

def Switch {k m : ℕ} (F : Frame k m) (B : Panel) (S : Finset (Fin k)) (a : Word k)
    (t : ℕ) (p q : Word k) (i : Fin k) : Prop :=
  i ∈ S ∧ F.side p ≠ F.side q ∧ ∃ r u, Hit F B S a t r p ∧ Hit F B S a t u q ∧
    ∀ j, j ≠ i → u j = r j

theorem make_switch (h : Rigid F B S) (x : Hit F B S a t r p)
    (y : Hit F B S a t u q) (hd : F.side p ≠ F.side q) :
    ∃ i, Switch F B S a t p q i ∧ Near (F.z t p i) (F.z t q i) := by
  obtain ⟨i, hb, hn⟩ := F.apart t x.valid p q (fun e ↦ hd (congrArg F.side e))
  have hi : i ∈ S := by
    by_contra hi
    exact hb ((fixed_bit x hi).trans (fixed_bit y hi).symm)
  exact ⟨i,⟨hi,hd,r,_,x,splice_winners h x y hd hi hn,
    fun j hj ↦ Function.update_of_ne hj _ _⟩,hn⟩

theorem reverse_switch {i : Fin k} (d : Switch F B S a t p q i) :
    Switch F B S a t q p i := by
  obtain ⟨hi, he, r, u, x, y, hu⟩ := d
  exact ⟨hi,he.symm,u,r,y,x,fun j hj ↦ (hu j hj).symm⟩

/-- All newly accepted rows have the same bit in the changed coordinate. -/
theorem gained (x : Hit F B S a t r p) (y : Hit F B S a t u q)
    {i : Fin k} (hi : i ∈ S) (hu : ∀ j, j ≠ i → u j = r j) (hd : p ≠ q) :
    (q i = F.aim i ↔ u i < r i) := by
  have hbad : ¬ Accept F S a t r q i := by
    intro hg
    have hw : Wins F S a t r q := by
      intro j
      by_cases hj : j = i
      · exact hj.symm ▸ hg
      · simpa [Accept,hu j hj] using y.win j
    exact hd ((unique_winner F S a x.valid x.clean).unique x.win hw)
  rw [Accept,if_pos hi] at hbad
  have ha := moving_bit y hi
  by_cases hq : q i = F.aim i
  · have hx := ha.mp hq
    have hn : ¬ t + r i < F.z t q i := fun he ↦ hbad (iff_of_true hq he)
    exact iff_of_true hq (by omega)
  · have hx := mt ha.mpr hq
    have hn : t + r i < F.z t q i := by
      by_contra he
      exact hbad (iff_of_false hq he)
    exact iff_of_false hq (by omega)

end GoodBox
