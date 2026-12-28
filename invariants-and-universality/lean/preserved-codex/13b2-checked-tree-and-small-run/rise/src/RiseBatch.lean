import RiseSelection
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

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}

def NextOffer (V : ZFCModel.{0}) (L R A i j F t w : V.obj) :=
  ∃ u d p, V.atPair F u d ∧ V.atPair L t u ∧ Bank13B2.Prefix V d j p ∧ PickLast V R L A i p t w

theorem dNextOffer (V : ZFCModel.{0}) (L R A i j F t w : Nat) :
    V.D (fun s => NextOffer V (s L) (s R) (s A) (s i) (s j) (s F) (s t) (s w)) := by
  unfold NextOffer Bank13B2.Prefix
  repeat first | apply dPick | apply ZFCModel.D.atPair | apply ZFCModel.D.atom
               | apply ZFCModel.D.orderedEq | apply ZFCModel.D.iff | apply ZFCModel.D.every
               | apply ZFCModel.D.both | apply ZFCModel.D.some

theorem batch_last (sys : System V P L T D₀ φ₀ ψ₀) (ha : V.mem a V.omegaTwo)
    (l : Cut V P a Q) (k : Cut V P (V.succ a) R) (e : Restricted V L Q E)
    (cp : Reading.ClosedPrefixes V A) (sa : V.mem (V.succ a) A) (u : Lift V Q R L a A)
    (m : Reading.Master V Q L A b) (j : Front V P Q L A a b F) :
    ∃ U B f, Screen V Q E b U ∧ V.Map f U B ∧
      ∀ t, V.mem t U → NextOffer V L R A a (V.succ a) F t (V.app f t) := by
  let M : Presentation (internalOrder (cut_order sys.iter.orderOn l)) :=
    ⟨Q,E,fun _ => Iff.rfl,e⟩
  obtain ⟨_,r⟩ := V.relate Q (children V (V.sUnion R))
    (push L (push R (push A (push a (push (V.succ a) (V.env F))))))
    (fun s => NextOffer V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) (s 1)) (by apply dNextOffer)
  change V.Rel Q _ _ (NextOffer V L R A a (V.succ a) F) at r
  suffices ∃ U f, Screen V Q E b U ∧ V.Map f U (children V (V.sUnion R)) ∧
      ∀ t, V.mem t U → NextOffer V L R A a (V.succ a) F t (V.app f t) by
    obtain ⟨_,_,c,f,q⟩ := this
    exact ⟨_,_,_,c,f,q⟩
  apply select_screen (graph_order M) (fun _ v => ((e _ _).mp v).1) m.1 r
  intro y y₀ v
  have o := cut_order sys.iter.orderOn l
  obtain ⟨t,d,c,x,x₀,xy,xt⟩ := j.2.2 _ y₀ ((e _ _).mp v).2.2
  obtain ⟨t₀,_,d₀,d₁,z,z₀,tz⟩ := j.1 _ _ c
  have az := ord_mem V.laws.omegaTwo_spec.1.1 ha
  have z₁ := (l _).mpr ⟨prefix_condition sys.iter d₀ az z₀,prefix_early z₀⟩
  have xz := o.transitive _ _ _ x₀ t₀ z₁ xt tz
  obtain ⟨p,g⟩ := prefix_exists V d (V.succ a)
  have p₀ := (k _).mpr ⟨prefix_condition sys.iter d₀
    (ord_mem V.laws.omegaTwo_spec.1.1 (next_coord ha)) g,prefix_early g⟩
  have mx := strengthen_master o m x₀ (o.transitive _ _ _ x₀ y₀ m.1 xy ((e _ _).mp v).2.2)
  have pz := (Bank13B2.shorten g (fun _ h => (V.mem_succ _ _).mpr (.inl h))).mpr z₀
  obtain ⟨q,w,b,j',w',s⟩ := exact_successor sys ha l k u p₀ (cp _ _ _ d₁ sa g) pz mx xz
  have sm : V.mem w (children V (V.sUnion R)) :=
    (V.laws.union_spec _ _).mpr ⟨_,(V.laws.union_spec _ _).mpr ⟨_,
    (V.laws.union_spec _ _).mpr ⟨_,s.1,w'⟩,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,
    (V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩
  exact ⟨_,_,x₀,(e _ _).mpr ⟨x₀,y₀,xy⟩,sm,t,d,p,c,xt,g,q,b,j',w',s⟩

end IU13B2.Dyadic.InternalTree.Rise
