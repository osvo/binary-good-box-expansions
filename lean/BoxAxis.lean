import BoxUnique

/-! A nonconstant panel with stable proper restrictions has an oriented axis. -/
open Finset
namespace GoodBox

variable {k m : ℕ} {F : Frame k m} {B : Panel} {S : Finset (Fin k)}
  {a p q : Word k} {t v : ℕ} {r u : Off k}

theorem not_flexible {w : Word k} (h : ¬ Flex F B S a t)
    (x : Hit F B S a t r p) (y : Hit F B S a t u w) : F.side p = F.side w := by
  by_contra he
  exact h ⟨r,p,u,w,x,y,he⟩

theorem some_flexible (hs : Span B k m) (mx : Mixed F B S a) :
    ∃ t, Flex F B S a t := by
  by_contra he
  have nf (l : ℕ) : ¬ Flex F B S a l := fun h ↦ he ⟨l,h⟩
  have ti : Time B B.first := ⟨le_rfl, hs.2.1⟩
  obtain ⟨r₀,w,_,x,_,_⟩ :=
    common_hits F S a hs ti ti B.lo le_rfl (Nat.le_succ_of_le hs.2.2.2)
  have steady (l : ℕ) (hl : B.first ≤ l) (hl' : l ≤ B.last) :
      ∀ u z, Hit F B S a l u z → F.side w = F.side z := by
    induction l, hl using Nat.le_induction with
    | base => exact fun _ _ hz ↦ not_flexible (nf _) x hz
    | succ l h ih =>
      intro u z hz
      have tt : Time B l := ⟨h, by omega⟩
      obtain ⟨y, p', q', yp, yq,_⟩ :=
        common_hits F S a hs tt hz.time B.lo le_rfl (Nat.le_succ_of_le hs.2.2.2)
      exact (ih tt.2 y p' yp).trans ((transport yp yq).trans (not_flexible (nf _) yq hz))
  obtain ⟨t,r,p,v,u,q,hx,hy,hd⟩ := mx
  exact hd ((steady t hx.time.1 hx.time.2 r p hx).symm.trans
    (steady v hy.time.1 hy.time.2 u q hy))

structure Axis {k m : ℕ} (F : Frame k m) (B : Panel) (S : Finset (Fin k))
    (a p q : Word k) (i : Fin k) : Prop where
  mem : i ∈ S
  diff : F.side p ≠ F.side q
  high : p i ≠ F.aim i
  low : q i = F.aim i
  only : ∀ {l s w}, Hit F B S a l s w → w = p ∨ w = q
  close : ∀ {l}, Flex F B S a l → Near (F.z l p i) (F.z l q i)

theorem orient {i : Fin k} (h : Rigid F B S) (d : Switch F B S a t p q i)
    (hh : p i ≠ F.aim i) : Axis F B S a p q i := by
  have hs := d
  obtain ⟨hi,hd,r,u,x,y,_⟩ := d
  have hm : Mixed F B S a := ⟨t,r,p,t,u,q,x,y,hd⟩
  refine ⟨hi,hd,hh,bit_complement (patterns_differ h x y hd hi).symm hh.symm,?_,?_⟩
  · intro l s w z
    by_cases hp : F.side w = F.side p
    · exact Or.inl (patterns_same h hm z x hp)
    · exact Or.inr (patterns_same h hm z y (bit_complement hp hd.symm))
  · intro l fl
    obtain ⟨r',u',hx,hy⟩ := choose_order h x y hd fl
    obtain ⟨j,e,hn⟩ := make_switch h hx hy hd
    rwa [single_switch h hs e]

theorem axis_exists (hs : Span B k m) (h : Rigid F B S) (mx : Mixed F B S a) :
    ∃ p q i, Axis F B S a p q i := by
  obtain ⟨t,r,p,u,q,x,y,hd⟩ := some_flexible hs mx
  obtain ⟨i,d,_⟩ := make_switch h x y hd
  by_cases hh : p i = F.aim i
  · have hq : q i ≠ F.aim i := hh ▸ (patterns_differ h x y hd d.1).symm
    exact ⟨q,p,i,orient h (reverse_switch d) hq⟩
  · exact ⟨p,q,i,orient h d hh⟩

end GoodBox
