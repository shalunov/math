import IU13BMountPolicyCodeOriented
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
namespace Policies
variable {b : GStarAtoms M} {d₀ : Book M}
variable {J K O V I E G L N Y Z X R₀ χ Γ W₀ P₀ X₀ B₀ U₀ V₀ A₀ : M.obj}
variable {Payload Marks rankX Clock append raw ii typ start act pos after pre : M.obj}
variable {k i j u s m a' c h' p' z' x' t' : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 30000000

open IU13B1.RankClock IU13B1.RankClock.Rule5.Frame IU13B1.RankClock.Rule5.Frame.Uniform
namespace NodeCode
variable {Prod Raw Idx Window Free Nm Var Global q α β key : M.obj}

open Rule5.HistoryMark Rule5.Scope
variable {EncName Pool Names namedδ Par Codes FF EL ER ML MR Mk Fl Fr Bdy Sats Tower θ Sat mark : M.obj}

variable {νL : M.obj}

variable {Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par}

variable (e : Equipped a₀ Tree Subtype High Cap)

variable {η bank : M.obj}

variable {Tree' Subtype' High' Cap' θ' Tower' νL' Pool' Par' D' T' : M.obj}
variable {a₁ : Materials M δ W θ' Tower' νL' Pool' Par'}

def HasOpening (a : Materials M δ W θ Tower νL Pool Par) (Tree Clock Sub : M.obj) :=
  ∃ H C, ∃ e : Equipped a Tree Sub H C, RuleSeven e ∧ Nonempty (Start e Clock)

/-- The same ledger and ranked tuple syntax supply a ground reachability
policy for one sign. The two anchors can vary independently. -/
theorem openings [Countable M.obj] (a : Materials M δ W θ Tower νL Pool Par)
    (b : Materials M δ W θ' Tower' νL' Pool' Par')
    (wd : Woodin M δ) (dk : M.mem δ κ)
    (low : M.mem Tree (M.app Tower νL)) (low' : M.mem Tree' (M.app Tower' νL'))
    (d : Current.Delay M D T Γ Tree) (d' : Current.Delay M D' T' Γ Tree')
    (orig : Current.Dual M δ κ Clock Γ B Tree Tree') (Sub Sub' : M.obj) :
    HasOpening a Tree Clock Sub ∨ HasOpening b Tree' Clock Sub' := by
  obtain ⟨e⟩ := a.equip Tree Sub M.empty M.empty
  obtain ⟨f⟩ := b.equip Tree' Sub' M.empty M.empty
  obtain ⟨h,c,s⟩ := e.bind_seven Sub
  obtain ⟨h',c',s'⟩ := f.bind_seven Sub'
  obtain ⟨_,gen,_⟩ := IU11121.Forcing.generate (levyOrder M δ) (levy_empty M δ)
  rcases select_sign (e.bind Sub h c) (f.bind Sub' h' c') wd dk s s' low low' d d' orig gen with u|v
  · exact .inl ⟨_,_,_,s,u⟩
  exact .inr ⟨_,_,_,s',v⟩

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
