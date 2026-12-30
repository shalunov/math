import IU13BMountNearBackward
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B1.RankClock IU13B1.RankClock.Rule5 IU13B1.RankClock.Rule5.Frame
open IU13B1.RankClock.Rule5.Scope
namespace Arena.Policies.NodeCode.Witness
set_option maxHeartbeats 45000000
set_option maxRecDepth 16000
variable {M : ZFCModel.{0}} {δ W θ Tower νL Pool Par Tree Subtype High Cap : M.obj}
variable {a₀ : Materials M δ W θ Tower νL Pool Par} {e : Equipped a₀ Tree Subtype High Cap}
variable {α β η τ d n k q B U V A C T D F Z S L R w p x y a b c f u t s g i m h G K j r : M.obj}

variable {νH X v Γ ρ μ E P P' f' C₀ J z Clock : M.obj}
variable {a₁ : Materials M δ W θ Tower νL (M.app W δ) M.empty}
variable {e₁ : Equipped a₁ Tree Subtype High Cap} {r₁ : IU13B2.Dyadic.InternalTree.Loom.GStarRound M}

variable {p₀ : Policy e₁ Clock νH} {h₀ Worlds : M.obj}
open IU13B2.Dyadic.InternalTree

open IU13B1.NativeGstar
variable {σ old args ξ base y₀ l Nxt raw Lab Space : M.obj}


namespace Near
variable {Small Low Ω Zero One Two Three Four Five Six Seven Var namedδ Raw EncName Vt : M.obj}
namespace Branch

theorem slots_code (Z T X k ν g : Nat) :
    Scope.codesIn (fun N _ r => Slots N (r Z) (r T) (r X) (r k) (r ν) (r g)) := by
  refine Scope.ciChange (Scope.ciAnd (Scope.ciEntry g Z T) (Scope.ciAnd
    (Scope.ciAll (Scope.ciAll (Scope.ciImp (Scope.ciMem 1 (k+2))
      (Scope.ciImp (Scope.ciEntry (X+2) 1 0)
        (Scope.ciSome (Scope.ciSome (Scope.ciAnd (next_code 3 1)
          (Scope.ciAnd (Scope.ciOrdered 0 3 2) (Scope.ciEntry (g+4) 1 0)))))))))
    (Scope.ciSome (Scope.ciAnd (next_code (k+1) 0) (Scope.ciEntry (g+1) 0 (ν+1)))))) ?_
  intro N U tr r m
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · constructor
    · intro h j a jk ja
      have ax := (ordered_parts tr (tr _ (m X) _ ja)).2
      obtain ⟨i,_,y,_,hi,hy,p⟩ := h j (tr _ (m k) _ jk) a ax jk ja
      exact ⟨i,y,hi,hy,p⟩
    intro h j _ a _ jk ja
    obtain ⟨i,y,hi,hy,p⟩ := h j a jk ja
    obtain ⟨iu,yu⟩ := ordered_parts tr (tr _ (m g) _ p)
    exact ⟨i,iu,y,yu,hi,hy,p⟩
  constructor
  · rintro ⟨i,_,h,z⟩
    exact ⟨i,h,z⟩
  rintro ⟨i,h,z⟩
  exact ⟨i,(ordered_parts tr (tr _ (m g) _ z)).1,h,z⟩

theorem truth_code (C Sat g B : Nat) :
    Scope.codesIn (fun N _ r => Loom.typeTruth N (r C) (r Sat) (r g) (r B)) := by
  refine Scope.ciChange (Scope.ciAll (Scope.ciIff (Scope.ciMem 0 (B+1))
    (Scope.ciAnd (Scope.ciMem 0 (C+1)) (Scope.ciEntry (Sat+1) 0 (g+1))))) ?_
  intro N U tr r m
  exact ⟨fun test x => ⟨fun h => (test x (tr _ (m B) _ h)).mp h,
    fun h => (test x (tr _ (m C) _ h.1)).mpr h⟩,fun h x _ => h x⟩

end Branch
end Near
end Arena.Policies.NodeCode.Witness
end IU13B1.Neeman
