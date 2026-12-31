import BoxFront

/-! Crossing times give many mixed panels, each with one fixed orientation. -/
open Finset
namespace GoodBox

variable {k m : ℕ} {a : Off k} {t l u : ℕ} {D : Front k m a} {B C : Panel}

def First (D : Front k m a) (l t : ℕ) : Prop :=
  Valid m t ∧ Deep D t l ∧ ∀ v, Valid m v → Deep D v l → t ≤ v

def Rise (D : Front k m a) (B : Panel) : Prop :=
  Span B k m ∧ First D B.hi B.last ∧
    (¬ Deep D B.first B.lo) ∧ Deep D (B.first+1) B.lo

theorem depth_mono {j : ℕ} (h : Deep D t l) (hj : j ≤ l) : Deep D t j := by
  obtain ⟨p,hp,hs⟩ := h
  exact ⟨p,hp,fun i ↦ lt_of_le_of_lt (Nat.add_le_add_left hj _) (hs i)⟩

theorem first_depth (hm : 1 ≤ m) (h : Deep D m l) : ∃ t, First D l t := by
  classical
  have he : ∃ t, Valid m t ∧ Deep D t l := ⟨m,⟨hm,le_rfl⟩,h⟩
  exact ⟨Nat.find he,(Nat.find_spec he).1,(Nat.find_spec he).2,
    fun v hv hd ↦ Nat.find_min' he ⟨hv,hd⟩⟩

theorem first_after_one (h : First D l t) : 1 < t := by
  have ht := h.1.1
  have he : t ≠ 1 := by
    intro he
    subst t
    exact depth_start D l h.2.1
  omega

theorem build_rise (hm : 1 ≤ m) (h : Deep D m u) (hl : l + buffer k ≤ u) :
    ∃ B, B.lo = l ∧ B.hi = u ∧ Rise D B := by
  have hlu : l ≤ u := by omega
  obtain ⟨s,hs⟩ := first_depth hm (depth_mono h hlu)
  obtain ⟨v,hv⟩ := first_depth hm h
  have h₁ := first_after_one hs
  have hsv := hs.2.2 v hv.1 (depth_mono hv.2.1 hlu)
  have h₂ := hv.1.2
  have he : s - 1 + 1 = s := by omega
  refine ⟨⟨s-1,v,l,u⟩,rfl,rfl,⟨by dsimp; omega,by dsimp; omega,h₂,hl⟩,hv,?_,?_⟩
  · intro hd
    have := hs.2.2 (s-1) ⟨by omega,by omega⟩ hd
    omega
  · change Deep D (s-1+1) l
    rw [he]; exact hs.2.1

theorem rises_ordered (h : Rise D B) (h' : Rise D C)
    (hg : B.hi + buffer k ≤ C.lo) (ha : ∀ i, m + C.hi + buffer k ≤ a i) : Before B C := by
  have hb := h'.1.2.2.2
  have hc : Valid m C.first := ⟨h'.1.1,h'.1.2.1.trans h'.1.2.2.1⟩
  have hv : Valid m (C.first+1) := by
    have hu := h'.1.2.2.1
    have hf := h'.1.2.1
    have hlt : C.first ≠ C.last := by
      intro he
      have hh := h'.2.1.2.1
      rw [← he] at hh
      exact h'.2.2.1 (depth_mono hh (by omega))
    exact ⟨by omega,by omega⟩
  have hd := depth_step (l := B.hi) D hc hv
    (fun i ↦ by have := ha i; omega) (depth_mono h'.2.2.2 hg)
  exact ⟨h.2.1.2.2 _ hc hd,by unfold buffer at hg; omega⟩

theorem rise_mixed (h : Rise D B) (ha : ∀ i, m + B.hi + buffer k ≤ a i) :
    ∃ w, Mixed (face D w) B univ (fixed k) := by
  have sp := h.1
  have ht : Time B B.first := ⟨le_rfl,sp.2.1⟩
  have hv : Time B B.last := ⟨sp.2.1,le_rfl⟩
  obtain ⟨p,hp,hd⟩ := h.2.1.2.1
  obtain ⟨r,q,w,x,y,_⟩ :=
    common_hits (face D p) univ (fixed k) sp ht hv B.lo le_rfl (Nat.le_succ_of_le sp.2.2.2)
  have hw := (unique_winner _ univ (fixed k) y.valid y.clean).unique y.win
    (depth_forces D hd (fun i ↦ (y.bounds i).2))
  subst w
  refine ⟨p,_,_,_,_,_,_,x,y,?_⟩
  intro he
  have hq : D.side q = true := he.trans hp
  have hu : ∀ i, B.first + r i ≤ a i := by
    intro i
    have := ha i
    have := x.bounds i
    have := x.valid.2
    omega
  have hz := depth_winner D x.win x.clean hu
  exact h.2.2.1 ⟨q,hq,fun i ↦ lt_of_le_of_lt
    (Nat.add_le_add_left (x.bounds i).1 _) (hz i)⟩

end GoodBox
