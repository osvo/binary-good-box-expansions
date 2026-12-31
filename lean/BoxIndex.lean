import BoxStrip

/-! Construct the abstract half-strip without assuming a particular parity split. -/
namespace GoodBox

variable {k m : ℕ} {a : Off k} {f : Labels k}

structure Selection (k m : ℕ) (f : Labels k) where
  layer : ℕ → Word k → ℕ
  copy : ℕ → Word k → Copy k
  onPair : ∀ t, Valid m t → ∀ p, layer t p = t ∨ layer t p = t+1
  bits : ∀ t, Valid m t → ∀ p, parity (f (layer t p) (copy t p)) = p

theorem select_rows (H : Strip k m a f) (hk : 1 ≤ k) :
    Nonempty (Selection k m f) := by
  have he (t : ℕ) (p : Word k) :
      ∃ x : ℕ × Copy k, Valid m t → (x.1 = t ∨ x.1 = t+1) ∧ parity (f x.1 x.2) = p := by
    by_cases ht : Valid m t
    · obtain ⟨v,j,h⟩ := parity_exists H hk ht p
      exact ⟨(v,j),fun _ ↦ h⟩
    · exact ⟨(0,⟨0,Nat.pow_pos (by decide)⟩),fun h ↦ (ht h).elim⟩
  let g := fun t p ↦ (he t p).choose
  exact ⟨⟨fun t p ↦ (g t p).1, fun t p ↦ (g t p).2,
    fun t ht p ↦ ((he t p).choose_spec ht).1,
    fun t ht p ↦ ((he t p).choose_spec ht).2⟩⟩

theorem selection_range (R : Selection k m f) {t : ℕ} (ht : Valid m t) (p : Word k) :
    1 ≤ R.layer t p ∧ R.layer t p ≤ 2*m := by
  have := R.onPair t ht p
  unfold Valid at ht
  omega

theorem next_selection (H : Strip k m a f) (R : Selection k m f)
    {t : ℕ} (ht : Valid m t) (ht' : Valid m (t+1)) (p : Word k) :
    (R.layer t p = R.layer (t+1) p ∧ R.copy t p = R.copy (t+1) p) ∨
      (R.layer t p = t ∧ R.layer (t+1) p = t+2) := by
  have hs := R.onPair t ht p
  have hv := R.onPair (t+1) ht' p
  by_cases h : R.layer t p = t ∧ R.layer (t+1) p = t+2
  · exact Or.inr h
  · exact Or.inl (parity_unique H (selection_range R ht p) (selection_range R ht' p)
      (by omega) (by omega) ((R.bits t ht p).trans (R.bits (t+1) ht' p).symm))

theorem stable_side (H : Strip k m a f) (R : Selection k m f)
    {t : ℕ} (ht : Valid m t) (p : Word k) :
    oddBit (R.layer 1 p) = oddBit (R.layer t p) := by
  obtain ⟨hl,hu⟩ := ht
  induction t, hl using Nat.le_induction with
  | base => rfl
  | succ t hl ih =>
    have h' : Valid m t := ⟨hl,by omega⟩
    rw [ih h'.2]
    rcases next_selection H R h' ⟨by omega,hu⟩ p with h|h
    · rw [h.1]
    · rw [h.1,h.2]; exact oddBit_two t

def toFront (H : Strip k m a f) (hm : 1 ≤ m) (R : Selection k m f) : Front k m a where
  side p := oddBit (R.layer 1 p)
  d t p := depth a (f (R.layer t p) (R.copy t p))
  start := by
    intro p hp
    have h := R.onPair 1 ⟨le_rfl,hm⟩ p
    have h1 : R.layer 1 p = 1 := by
      simp only [oddBit,decide_eq_true_eq] at hp
      omega
    obtain ⟨i,hi⟩ := H.boundary _ (Or.inl h1) (R.copy 1 p)
    exact ⟨i,depth_mark _ i hi⟩
  range := by
    intro t ht p i
    have h := selection_range R ht p
    exact depth_in_range _ i (H.range _ h.1 h.2 _ i)
  serve := by
    intro t ht p q hpq
    have hp := selection_range R ht p
    have hq := selection_range R ht q
    have h₁ := R.onPair t ht p
    have h₂ := R.onPair t ht q
    have ne : R.layer t p ≠ R.layer t q ∨ R.copy t p ≠ R.copy t q := by
      by_contra hn
      have h₃ : R.layer t p = R.layer t q := by tauto
      have h₄ : R.copy t p = R.copy t q := by tauto
      have hb := R.bits t ht p
      rw [h₃,h₄,R.bits t ht q] at hb
      exact hpq hb.symm
    obtain ⟨i,hi⟩ := H.serve _ _ hp.1 hp.2 hq.1 hq.2 (by omega) (by omega) _ _ ne
    refine ⟨i,?_,depth_near _ _ i (H.range _ hp.1 hp.2 _ i) (H.range _ hq.1 hq.2 _ i) hi⟩
    rw [← R.bits t ht p,← R.bits t ht q]
    exact oddBit_ne hi
  stay := by
    intro t ht hv
    refine ⟨oddBit (t+1),?_⟩
    intro p he
    have ho := (stable_side H R ht p).symm.trans he
    rcases next_selection H R ht hv p with h|h
    · rw [h.1,h.2]
    · rw [h.1] at ho
      exact (oddBit_ne (x := t) (y := t+1) (Or.inl rfl) ho).elim

end GoodBox
