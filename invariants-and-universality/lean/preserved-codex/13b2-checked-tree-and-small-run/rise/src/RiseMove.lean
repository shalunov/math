import RiseAssemble
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Construction Cross

theorem in_small [Countable V.obj] (i : Describes Condition φ₀)
    (j : Describes SyntaxAll.Graph ψ₀) (k : DescribesRequest θ₀) :
    TransferStep V φ₀ ψ₀ θ₀ V.omegaTwo V.omega V.empty := by
  rintro P L T D ⟨c,d,e,f⟩ a t Q R E ha ht left right l ⟨N,B,_,_,m,n,g⟩ A count ops st launch₀
  have te : t = V.succ a := V.laws.ext _ _ fun x => (ht x).trans (V.mem_succ _ _).symm
  subst t
  have it : Iteration V P L T D := ⟨c,d,e,f⟩
  let Z := graph (cut_order it.orderOn left)
  let M : Presentation (internalOrder (cut_order it.orderOn left)) :=
    ⟨Q,E,fun _ => Iff.rfl,l⟩
  obtain ⟨X,Y,b⟩ := localized Z a N B
  obtain ⟨r,u⟩ := sliced M Z b g
  have cut : Cross.Stage.Slice V Q a T D X Y := ⟨fun p v _ => r p v,fun p v w _ => u p v w⟩
  let σ := Cross.Stage.from_slice it ha (next_coord ha) left right b cut
  have sc : σ.site.carrier = Q := graph_carrier _
  have st' : Stems V σ.site.carrier A := by rw [sc]; exact st
  apply countable_lift σ _ k count (agency_change M σ.site ops) st' launch₀
  intro G h
  obtain ⟨W⟩ := stock_exists (σ.world h)
  obtain ⟨p,q,v⟩ := pair_pool M σ.site (σ.before h) i j m n W
  exact ⟨W,σ.realize_slice h W cut (local_realized σ.site b (σ.before h) W p q v)⟩

theorem move (V : ZFCModel.{0}) (i : Describes Condition φ₀)
    (j : Describes SyntaxAll.Graph ψ₀) (k : DescribesRequest θ₀) :
    TransferStep V φ₀ ψ₀ θ₀ V.omegaTwo V.omega V.empty := by
  let H : ZFCModel.{0} := ⟨IU11121.Hull.small V.toSets,IU11121.Hull.laws V.toSets V.laws⟩
  have c : Countable H.obj := Set.countable_range (fun i => IU11121.Hull.run V.toSets i 0)
  obtain ⟨φ,h⟩ := transferF φ₀ ψ₀ θ₀
  let s := push H.omegaTwo (push H.omega (H.env H.empty))
  exact (h V (fun i => (s i).val)).mp
    ((IU11121.Hull.holds V.toSets φ s).mp ((h H s).mpr (in_small (V := H) i j k)))

end IU13B2.Dyadic.InternalTree.Rise
