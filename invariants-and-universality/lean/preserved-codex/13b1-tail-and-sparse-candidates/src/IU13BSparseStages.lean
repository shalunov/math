import IU13BSparseReliable

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d s t u v n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}


variable (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (A₀ : Stock (s₀.world g)) (z₀ : Generic (tripleOrder A₀) (s₀.active g A₀))

open IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short


def Analysis (A : (s₀.world g).obj) :=
  let K := s₀.world g
  let e := checkInclusion s₀.site (s₀.before g)
  let b := factor_first z₀
  ∃ d, ∃ i : V.mem a d, ∃ d₀ : V.mem d V.omegaTwo, V.Cofinality V.omegaOne d ∧
    ∃ J, ∃ t : Cut V P d J, ∃ Y, ∃ v : Carrier e J a (segment V G Q) Y,
      let o := tail_order e (cut_order s₀.it.orderOn t) v
      let B := Cross.graph o
      ∃ u : Generic (internalOrder o) (projected e (segment V G J)),
      let W := extension B u
      let j := checkInclusion B u
      FactorTower j A₀ z₀ ∧ ∃ f, GraphName B (e.j a) (filterObj s₀.site (s₀.before g)) (e.j R) f ∧
        (∀ x y, real K x → real K y →
          (W.atPair (u.name f) (j.j x) (j.j y) ↔
            (Ext b).atPair (IU13B2.Dyadic.F b) (ck b x) (ck b y))) ∧
        ∀ h, Pairing K h → ∃ U, Evaluator B h K.empty (K.succ K.one) K.empty U ∧
          ∃ p r q t₀ D y H, p ∈ projected e (segment V G J) ∧ Reliable B h p r ∧
            Short.Trace B A f U r p ∧ q ∈ projected e (segment V G J) ∧ Digital B t₀ D y r p q ∧
            K.AtMost H K.omega ∧ K.sub H (C K) ∧ Short.Free B f q H ∧
            (∀ θ : Formula, ∀ w, real K w →
              (∀ x z, real K x → real K z →
                θ.holds K.mem (data K B.carrier B.edges t₀ D f U y x z w)) →
              ∃ yes x z, Collision B h t₀ D f U y H q yes θ w x z ∧
                ¬AtFull s₀ g t d₀ i yes t₀ D f U y x z) ∧
            ∀ P' L' T' D' φ' ψ', ∀ sys : System K P' L' T' D' φ' ψ',
              (AtOne sys A ∧ ClashAt sys A) ∨
              (Apart sys B A h p f r ∧ ¬AtOne sys A ∧
                ∀ B₀ : Presentation (tripleOrder A₀), ¬TripleEvent K A₀ z₀ B₀ A)

theorem stages [Countable V.obj] (sys : System V P L T D φ ψ) (m : Mounted s₀ X Y U H)
    {X₀ Y₀ P₀ T₀ C' : (s₀.world g).obj}
    (top : ∀ r, (s₀.world g).mem r T₀ ↔ CantorOpen (s₀.world g) r)
    (sigma : Generated (s₀.world g) (C (s₀.world g)) T₀ C')
    (prod : (s₀.world g).Product (C (s₀.world g)) (C (s₀.world g)) P₀)
    (sec : Sections (s₀.world g) (C (s₀.world g)) C' X₀)
    (co : complement (s₀.world g) P₀ X₀ Y₀)
    (l : RealRun.Later s₀ g A₀ z₀ X₀)
    (fail : ¬(SigmaTwo (s₀.world g) X₀ ∧ SigmaTwo (s₀.world g) Y₀)) :
    Analysis s₀ g A₀ z₀ X₀ := by
  obtain ⟨d,i,d₀,cf,J,t,Y,v,u,ft,f,f₀,j,all⟩ := bound s₀ g A₀ z₀ m l
  have o := ord_mem V.laws.omegaTwo_spec.1.1 d₀
  have c : Cut V J a Q := fun x => ⟨fun z =>
    ⟨cut_inside s₀.left t (o.1 _ i) _ z,((s₀.left _).mp z).2⟩,fun z =>
      (s₀.left _).mpr ⟨((t _).mp z.1).1,z.2⟩⟩
  let K := s₀.world g
  let e := checkInclusion s₀.site (s₀.before g)
  let B := Cross.graph (tail_order e (cut_order s₀.it.orderOn t) v)
  have := extension_countable s₀.site (s₀.before g)
  refine ⟨d,i,d₀,cf,J,t,Y,v,u,ft,f,f₀,j,?_⟩
  intro h h₀
  obtain ⟨U,ev⟩ := evaluator B h K.empty (K.succ K.one) K.empty
  obtain ⟨p,r,hp,a,tr⟩ := all h h₀ U ev
  have s := (segment_twice (G := G) s₀.left t (o.1 _ i)).symm
  obtain ⟨q,k,t₀,D,y,dig⟩ := quotient_reader sys d₀ t s₀.here c s₀.site (s₀.before g)
    (segment_generic sys.iter d₀ t g) s v B u hp (fun z m => (a.2 z m).1)
  obtain ⟨A,a₀,a₁,fr⟩ := freedom s₀ g A₀ z₀ m o i t v B f₀ (u.valid _ k)
  refine ⟨U,ev,p,r,q,t₀,D,y,A,hp,a,tr,k,dig,a₀,a₁,fr,?_,?_⟩
  · intro θ w hw schema
    obtain ⟨yes,x,z,hx,hz,nx,b,bad⟩ :=
      outside B tr dig.1 fr top sigma prod sec co a₀ a₁ hw schema fail
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,vis⟩ := dig.2
    exact ⟨yes,x,z,collision B dig.1 fr ev (fun u => (vis u).2.2.1) hx hz nx b bad,
      fun h => bad ((at_full s₀ g t d₀ i v yes _ _ _ _ _ _ _).mpr h)⟩
  intro _ _ _ _ _ _ sys'
  by_cases y : AtOne sys' X₀
  · exact .inl ⟨y,clash_at sys' top sigma prod sec co fail y⟩
  exact .inr ⟨(separate B sys' h₀ ev a tr).mpr y,y,fun M z => y (omega_one sys' z₀ M z)⟩

end IU13B1.Sparse
