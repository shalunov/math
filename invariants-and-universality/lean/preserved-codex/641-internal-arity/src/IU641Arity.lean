import IU641Lift
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


def t3 (M : Model.{u}) (x y z : M.obj) :=
  triple M (M.ordered M.empty x) (M.ordered M.one y) (M.ordered M.two z)

def InjectiveTriple (M : Model.{u}) (X t : M.obj) :=
  ∃ x y z, M.mem x X ∧ M.mem y X ∧ M.mem z X ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ t = t3 M x y z

def orderedDom (M : Model.{u}) (X : M.obj) :=
  pick M.empty fun B => ∀ t, M.mem t B ↔ InjectiveTriple M X t

theorem ordered_spec (M : Model.{u}) (X t : M.obj) :
    M.mem t (orderedDom M X) ↔ InjectiveTriple M X t := by
  apply pick_set
  let W := M.sUnion (M.pair M.omega X)
  obtain ⟨B,g⟩ := sep (M.power (M.power (M.power W))) (p:=InjectiveTriple M X)
    (by unfold InjectiveTriple t3 triple; fo)
  refine ⟨B,fun z => (g z).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨x,y,w,hx,hy,hw,_,_,_,rfl⟩ := h
  have bd (n : N M) (x) (e : M.mem x X) :
      M.mem (M.ordered n.v x) (M.power (M.power W)) := by
    have a : M.mem n.v W :=
      (M.union_spec _ _).mpr ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),n.ok⟩
    have c : M.mem x W :=
      (M.union_spec _ _).mpr ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),e⟩
    apply (M.power_spec _ _).mpr
    intro u hu
    rcases (M.pair_spec _ _ _).mp hu with rfl|rfl <;>
      apply (M.power_spec _ _).mpr <;> intro v hv <;>
      rcases (M.pair_spec _ _ _).mp hv with rfl|rfl <;> assumption
  apply (M.power_spec _ _).mpr
  intro u hu
  rcases (triple_mem _ _ _ _ _).mp hu with rfl|rfl|rfl
  · exact bd 0 x hx
  · exact bd (S 0) y hy
  · exact bd (S (S 0)) w hw

def forget (M : Model.{u}) (X t : M.obj) :=
  pick M.empty fun U => ∀ x, M.mem x U ↔ M.mem x X ∧ ∃ i, M.atPair t i x

theorem forgetV (X : M.obj) {t : Γ → M.obj} (ht : V A t) : V A (fun a => forget M X (t a)) := by
  unfold forget
  apply V.pick (V.const _)
  unfold Sets.atPair
  fo

theorem forget_t3 {X x y z : M.obj} (hx : M.mem x X) (hy : M.mem y X) (hz : M.mem z X) :
    forget M X (t3 M x y z) = triple M x y z := by
  have f (u) : M.mem u (forget M X (t3 M x y z)) ↔ M.mem u X ∧ ∃ i, M.atPair (t3 M x y z) i u := by
    apply pick_set
    apply sep
    unfold Sets.atPair
    fo
  apply M.ext
  intro u
  rw [f,triple_mem]
  constructor
  · rintro ⟨_,i,e⟩
    rcases (triple_mem _ _ _ _ _).mp e with l|l|l
    · exact .inl (op_inj (M:=M) l).2
    · exact .inr (.inl (op_inj (M:=M) l).2)
    · exact .inr (.inr (op_inj (M:=M) l).2)
  · rintro (rfl|rfl|rfl)
    · exact ⟨hx,_,(triple_mem _ _ _ _ _).mpr (.inl rfl)⟩
    · exact ⟨hy,_,(triple_mem _ _ _ _ _).mpr (.inr (.inl rfl))⟩
    · exact ⟨hz,_,(triple_mem _ _ _ _ _).mpr (.inr (.inr rfl))⟩

def OrderedWitness (M : Model.{u}) (X F : M.obj) :=
  GraphOn M F (orderedDom M X) X ∧ ∀ B, Full M X B →
    ∀ y, M.mem y X → ∃ t, InjectiveTriple M B t ∧ read M F t = y

theorem order_witness {X J : M.obj} (h : FixedJ M X J) : ∃ F, OrderedWitness M X F := by
  have good (t) (e : M.mem t (orderedDom M X)) : M.mem (read M J (forget M X t)) X := by
    obtain ⟨x,y,z,hx,hy,hz,a,b,c,rfl⟩ := (ordered_spec _ _ _).mp e
    rw [forget_t3 hx hy hz]
    exact h.1.2 _ ((triples_spec _ _ _).mpr ⟨_,_,_,hx,hy,hz,a,b,c,rfl⟩)
  obtain ⟨F,g,e⟩ := make_graph ((V.const J).rd (forgetV X (V.root M))) good
  refine ⟨F,g,?_⟩
  intro B b v hv
  obtain ⟨t,⟨x,y,z,hx,hy,hz,a,c,d,rfl⟩,q⟩ := h.2 _ b v hv
  have j := b.1 _ hx
  have k := b.1 _ hy
  have l := b.1 _ hz
  refine ⟨_,⟨x,y,z,hx,hy,hz,a,c,d,rfl⟩,?_⟩
  rw [e _ ((ordered_spec _ _ _).mpr ⟨x,y,z,j,k,l,a,c,d,rfl⟩),forget_t3 j k l,q]

def NoLower (M : Model.{u}) (X : M.obj) :=
  (¬ ∃ f, GraphOn M f (unaryDom M X) X ∧ ∀ B, Full M X B → ∀ z, M.mem z X →
    ∃ x, M.mem x B ∧ read M f (t1 M x) = z) ∧
  (¬ ∃ f, GraphOn M f (binaryDom M X) X ∧ ∀ B, Full M X B → ∀ z, M.mem z X →
    ∃ x y, M.mem x B ∧ M.mem y B ∧ x ≠ y ∧ read M f (t2 M x y) = z)

theorem no_lower {X : M.obj} (u : Unary M X) (b : Binary M X) : NoLower M X := by
  constructor
  · rintro ⟨f,g,e⟩
    obtain ⟨B,z,t,m,p⟩ := u f g
    obtain ⟨x,h,q⟩ := e B t z m
    exact p _ h q
  · rintro ⟨f,g,e⟩
    obtain ⟨B,z,t,m,p⟩ := b f g
    obtain ⟨x,y,h,l,d,q⟩ := e B t z m
    exact p _ _ h l d q

def Threshold3 (M : Model.{u}) (X : M.obj) :=
  (∃ F, OrderedWitness M X F) ∧ NoLower M X

theorem x3_threshold (ad : AD M) (reader : MarkedReader M) {J : M.obj}
    (hj : FixedJ M (Q M) J) :
    (∃ F, FixedJ M (X3 M) F) ∧ Unary M (X3 M) ∧ Binary M (X3 M) ∧ Threshold3 M (X3 M) := by
  obtain ⟨F,t⟩ := x3_from_reader ad reader hj
  obtain ⟨b,u⟩ := binary_from_reader ad reader
  exact ⟨⟨F,t⟩,u,b,order_witness t,no_lower u b⟩

end IU641.FO
