import RelayFallenNamesRows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

open IU11121.Hull

theorem finiteSlots.full {J : (V : ZFCModel.{0}) → (Nat → V.obj) → Prop}
    (c : codesIn (fun V _ r => J V r)) (f : finiteSlots r₀) :
    c.choose.holds V.mem r₀ ↔ J V r₀ := by
  obtain ⟨S,z⟩ := f.bound
  obtain ⟨H,i,p⟩ := reflects_pool V (universalParts c.choose) S
  have h (n) := i _ (z n)
  exact (p.agree _ (fun _ a => a) _ h).symm.trans (c.choose_spec V _ p.1 _ h)

def genericRows (V : ZFCModel.{0}) (P N T : V.obj) :=
  Labels V P T ∧ (∀ p, V.mem p P → ∃ u, V.atPair N u p) ∧
    ∀ u p, V.atPair N u p → V.atPair T p u

theorem ciFirstEntry (N p : Nat) :
    codesIn (fun V _ r => ∃ u, V.atPair (r N) u (r p)) := by
  apply ciChange (ciSome (ciEntry (N+1) 0 (p+1)))
  intro V H h r m
  exact ⟨fun ⟨u,_,x⟩ => ⟨u,x⟩,fun ⟨u,x⟩ => ⟨u,(Fragment.components h (h _ (m _) _ x)).1,x⟩⟩

theorem ciRowsForFilter (P N T : Nat) :
    codesIn (fun V _ r => genericRows V (r P) (r N) (r T)) :=
  ciAnd (ciLabels P T) (ciAnd (ciBall P (ciFirstEntry (N+1) 0))
    (ciForeachEntry N (ciEntry (T+2) 0 1)))

theorem genericRows.make (V : ZFCModel.{0}) (P : V.obj) :
    ∃ N T, genericRows V P N T := by
  obtain ⟨T,h,l⟩ := IU11121.Extension.family (x := P) (fun x _ => labels_total V P x)
  obtain ⟨N,r⟩ := V.relate (V.sUnion (V.sUnion T)) P (V.env T)
    (fun s => V.atPair (s 2) (s 1) (s 0)) (by int16410)
  refine ⟨N,T,h,fun _ i => ?_,?_⟩
  · obtain ⟨_,i'⟩ := l _ i
    exact ⟨_,(r.2 _ _ (IU11121.Extension.second_bound i') i).mpr i'⟩
  intro u p e
  obtain ⟨_,_,q,k,l'⟩ := r.1 _ e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) l'
  exact (r.2 _ _ q k).mp e

end IU13B2.Dyadic.InternalTree.Loom
