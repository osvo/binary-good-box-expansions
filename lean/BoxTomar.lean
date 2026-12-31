import BoxIndex

/-! Tomar's fifth open question. The bound holds without demanding that
rows from nonconsecutive layers be distinct. -/
namespace GoodBox

variable {k m : ℕ} {a : Off k} {f : Labels k}

def backward (m : ℕ) (f : Labels k) : Labels k := fun t ↦ f (2*m+1-t)

theorem reverse_strip (H : Strip k m a f) (hm : 1 ≤ m) : Strip k m a (backward m f) := by
  constructor
  · intro s hs ht j i
    exact H.range (2*m+1-s) (by omega) (by omega) j i
  · intro s hs j
    exact H.boundary (2*m+1-s) (by omega) j
  · intro s t hs hs' ht ht' h₁ h₂ j l h
    refine H.serve (2*m+1-s) (2*m+1-t) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) j l ?_
    exact h.imp_left (fun e he ↦ e (by omega))

theorem midpoint (H : Strip k m a f) (hm : 1 ≤ m) (R : Selection k m f)
    (U : Selection k m (backward m f)) (p : Word k) :
    R.layer m p = 2*m+1 - U.layer m p ∧ R.copy m p = U.copy m p := by
  have ht : Valid m m := ⟨hm, le_rfl⟩
  have hr := R.onPair m ht p
  have hu := U.onPair m ht p
  exact parity_unique H (selection_range R ht p) ⟨by omega,by omega⟩ (by omega) (by omega)
    ((R.bits m ht p).trans (U.bits m ht p).symm)

/-- Every k-output strip with input half-length m has an output of
half-length at most m plus the explicit constant gain k. -/
theorem strip_bound (hk : 1 ≤ k) (hm : 1 ≤ m) (H : Strip k m a f) :
    ∃ i, a i ≤ m + gain k := by
  have G := reverse_strip H hm
  obtain ⟨R⟩ := select_rows H hk
  obtain ⟨U⟩ := select_rows G hk
  apply front_bound (toFront H hm R) (toFront G hm U) hm
  · funext p
    change depth a (f (R.layer m p) (R.copy m p)) =
      depth a (f (2*m+1-U.layer m p) (U.copy m p))
    have he := midpoint H hm R U p
    rw [he.1,he.2]
  · intro p
    change oddBit (R.layer 1 p) ≠ oddBit (U.layer 1 p)
    have ht : Valid m m := ⟨hm, le_rfl⟩
    rw [stable_side H R ht p,stable_side G U ht p]
    have he := (midpoint H hm R U p).1
    have hu := U.onPair m ht p
    apply oddBit_ne
    unfold Near; omega

/-- Source quantifier order. The copy set has size 2^(k-1), and the
relation includes rows in the same input layer. -/
theorem bounded_gain (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℕ, ∀ m : ℕ, 1 ≤ m → ∀ (a : Fin k → ℕ), (∀ i, 1 ≤ a i) →
      ∀ f : Labels k, Strip k m a f → ∃ i, a i ≤ m + C :=
  ⟨gain k, fun _ hm _ _ _ h ↦ strip_bound hk hm h⟩

end GoodBox
