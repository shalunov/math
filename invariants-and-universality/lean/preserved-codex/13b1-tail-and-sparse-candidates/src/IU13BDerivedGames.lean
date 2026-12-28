import IU13BDerivedPlays

namespace IU13B1.Derived
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
variable {M : ZFCModel.{0}} {X N j A B U a b d f g t R S Y H κ δ l z : M.obj}
set_option maxHeartbeats 2300000

open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Safety
variable {p L D E F B C W T V I x y i u e v μ : M.obj}

def Fault (M : ZFCModel.{0}) (δ κ I A : M.obj) :=
  ∀ W L R p H U V, M.mem p κ → M.sub U H → M.sub V H →
    (∃ x e u v b, real M x ∧ real M e ∧ real M u ∧ real M v ∧
      Path M κ L R p x b ∧ Tracks M H U V b e u v ∧ ¬winII M M.omega I A x e u v) ∨
    ∃ S x e u v, token M M.omega S False ∧ real M x ∧ real M e ∧ real M u ∧ real M v ∧
      M.sub u e ∧ M.sub v e ∧ againstI M S x e u v ∧ winII M M.omega I A x e u v ∧
      ¬Seeds M δ κ W L R p H U V x e u v

theorem fault (w : Inaccessible M δ) (k : M.mem κ δ) (o : M.mem M.omega κ)
    (d : ¬determined M I A) : Fault M δ κ I A := by
  intro W L R p H U V hp su sv
  apply or_iff_not_imp_left.mpr
  intro n
  have projects : Projects M κ L R p H U V I A :=
    ⟨su,sv,fun _ _ _ _ _ a b c d l h => Classical.byContradiction fun r =>
      n ⟨_,_,_,_,_,a,b,c,d,l,h,r⟩⟩
  obtain ⟨μ,m,a⟩ := fill M κ W
  rcases dichotomy hp L R with ⟨_,f₀,z,h⟩|⟨_,y,h⟩
  · obtain ⟨T,S,F,t,s,b,l,g⟩ := decide_table a (f := f₀) (fun _ u => z.1 _ (z.2.1 _ u))
    apply Classical.byContradiction
    intro bad
    apply d
    refine .inl ⟨S,s,?_⟩
    intro x e u v hx he hu hv ux vx move win
    apply bad
    refine ⟨S,x,e,u,v,s,hx,he,hu,hv,ux,vx,move,win,?_⟩
    intro cover
    obtain ⟨p₀,path,_,j⟩ := play w k o m ux vx cover t b l
    apply obstruct z h path
    intro i hi
    obtain ⟨q,r⟩ := view_exists hi hi x e u v
    have hq := (t q).mpr (view_shape r hi (.inr ⟨id,rfl⟩) ux vx)
    exact (move i hi).trans ((at_view S r).trans (g q hq _ (j i hi q r)))
  exact (d (.inr (winning_second projects y h))).elim

end IU13B1.Derived
