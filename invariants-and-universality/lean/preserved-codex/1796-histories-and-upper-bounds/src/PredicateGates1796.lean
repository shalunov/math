import InternalHull1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

/-- Coordinates of the two assignments identified by an internal relation. -/
def Match (M : ZFCModel.{0}) (L x y : M.obj) :=
  ∀ i j a b, M.atPair L i j → M.atPair x i a → M.atPair y j b → a = b

def Project (M : ZFCModel.{0}) (L E D x : M.obj) :=
  ∃ y, M.mem y D ∧ Match M L x y ∧ Match M E y y

/-- Instruction zero is a conjunction with a projected predicate.
    Every other instruction gives complementation in the assignment space. -/
def Gate (M : ZFCModel.{0}) (V O a C D Z : M.obj) :=
  ∃ b L E s, a = M.ordered b s ∧ b = M.ordered L E ∧
    ∀ x, M.mem x Z ↔ M.mem x V ∧
      ((s = O ∧ M.mem x C ∧ Project M L E D x) ∨ (s ≠ O ∧ ¬M.mem x C))

variable {V L E P H C D Z a : M.obj}

def tag (M : ZFCModel.{0}) (L E s : M.obj) := M.ordered (M.ordered L E) s

theorem Gate.functional {Y : M.obj} (u : Gate M V M.empty a C D Z)
    (v : Gate M V M.empty a C D Y) : Z = Y := by
  obtain ⟨_,L,E,s,rfl,rfl,h⟩ := u
  obtain ⟨_,T,U,t,e,rfl,j⟩ := v
  obtain ⟨k,rfl⟩ := ordered_inj e
  obtain ⟨rfl,rfl⟩ := ordered_inj k
  exact M.laws.ext _ _ (fun x => (h _).trans (j x).symm)

theorem empty_match (M : ZFCModel.{0}) (x y : M.obj) : Match M M.empty x y :=
  fun _ _ _ _ h => (M.laws.empty_spec _ h).elim

theorem gate_id (h : M.sub C V) :
    Gate M V M.empty (tag M M.empty M.empty M.empty) C C C := by
  refine ⟨_,_,_,_,rfl,rfl,fun x => ⟨fun hx =>
    ⟨h _ hx,.inl ⟨rfl,hx,x,hx,empty_match _ _ _,empty_match _ _ _⟩⟩,?_⟩⟩
  rintro ⟨_,⟨_,q,_⟩|⟨n,_⟩⟩
  · exact q
  · exact (n rfl).elim

theorem gate_rules (M : ZFCModel.{0}) (V P : M.obj)
    (o : M.mem (tag M M.empty M.empty M.empty) P) :
    ∃ R, System M (M.power V) P R ∧
      ∀ a C D Z, M.mem a P → M.sub C V → M.sub D V → M.sub Z V →
        Gate M V M.empty a C D Z → Rule M R a C D Z := by
  obtain ⟨Q,q⟩ := M.cartesian (M.power V) (M.power V)
  obtain ⟨W,w⟩ := M.cartesian P Q
  obtain ⟨R,h⟩ := M.relate W (M.power V) (push V (M.env M.empty))
    (fun s => ∃ a C D t, s 0 = M.ordered a t ∧ t = M.ordered C D ∧
      Gate M (s 2) (s 3) a C D (s 1)) (by unfold Gate Project Match; sets16410)
  change M.Rel W (M.power V) R (fun u z => ∃ a C D t, u = M.ordered a t ∧
    t = M.ordered C D ∧ Gate M V M.empty a C D z) at h
  have fwd (a C D Z) (ha : M.mem a P) (c : M.sub C V) (d : M.sub D V) (z : M.sub Z V)
      (g : Gate M V M.empty a C D Z) : Rule M R a C D Z := by
    have p := prod_hit w ha (prod_hit q ((M.laws.power_spec _ _).mpr c)
      ((M.laws.power_spec _ _).mpr d))
    exact ⟨_,_,rfl,rfl,(h.2 _ _ p ((M.laws.power_spec _ _).mpr z)).mpr ⟨a,C,D,_,rfl,rfl,g⟩⟩
  have rev (a C D Z) (r : Rule M R a C D Z) : Gate M V M.empty a C D Z := by
    obtain ⟨_,_,rfl,rfl,k⟩ := r
    obtain ⟨b,x,y,_,e,rfl,g⟩ := ((domain_rel h _ _).mp k).2.2
    obtain ⟨rfl,l⟩ := ordered_inj e
    obtain ⟨rfl,rfl⟩ := ordered_inj l
    exact g
  refine ⟨R,⟨fun _ _ _ _ _ p s => (rev _ _ _ _ p).functional (rev _ _ _ _ s),?_⟩,fwd⟩
  intro x hx
  have sub := (M.laws.power_spec _ _).mp hx
  exact ⟨_,o,fwd _ _ _ _ o sub sub sub (gate_id sub)⟩

def Links (M : ZFCModel.{0}) (L : M.obj) :=
  ∀ x, M.mem x L → ∃ i j, M.mem i M.omega ∧ M.mem j M.omega ∧ x = M.ordered i j

theorem no_links (M : ZFCModel.{0}) : Links M M.empty :=
  fun _ h => (M.laws.empty_spec _ h).elim

theorem instructions (M : ZFCModel.{0}) (gch : M.GCH) :
    ∃ P, Below M P ∧ ∀ L E s, Links M L → Links M E → M.mem s M.omega →
      M.mem (tag M L E s) P := by
  obtain ⟨W,w⟩ := M.cartesian M.omega M.omega
  obtain ⟨B,b⟩ := M.cartesian (M.power W) (M.power W)
  obtain ⟨P,p⟩ := M.cartesian B M.omega
  have u := omega_below M
  have v := (u.prod u w).pow gch
  have enc (L) (h : Links M L) := (M.laws.power_spec W L).mpr
    (show M.sub L W from fun _ hx => (w _).mpr (h _ hx))
  exact ⟨P,(v.prod v b).prod u p,fun _ _ _ hl he hs =>
    prod_hit p (prod_hit b (enc _ hl) (enc _ he)) hs⟩

end IU1796.History
