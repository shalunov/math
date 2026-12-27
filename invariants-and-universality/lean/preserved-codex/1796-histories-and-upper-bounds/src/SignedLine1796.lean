import ExactScaling1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {Q R S A : M.obj}

/-- Canonical sign-magnitude codes. There is no second code for zero. -/
def SignedLine (M : ZFCModel.{0}) (Q R S : M.obj) :=
  ∀ z, M.mem z S ↔ (∃ a, M.mem a R ∧ z = M.ordered M.empty a) ∨
    (∃ a, M.mem a R ∧ a ≠ Q ∧ z = M.ordered M.one a)

theorem signed_line (Q : M.obj) (small : Below M R) :
    ∃ S, SignedLine M Q R S ∧ Below M S := by
  obtain ⟨T,t⟩ := M.cartesian M.omega R
  obtain ⟨S,s⟩ := M.cut T (push M.empty (push M.one (push Q (M.env R))))
    (fun w => (∃ a, M.mem a (w 4) ∧ w 0 = M.ordered (w 1) a) ∨
      (∃ a, M.mem a (w 4) ∧ a ≠ w 3 ∧ w 0 = M.ordered (w 2) a)) (by sets16410)
  refine ⟨S,fun z => ⟨fun p => ((s z).mp p).2,fun p => (s z).mpr ⟨?_,p⟩⟩,
    ((omega_below M).prod small t).mono (sub_bound (fun _ h => ((s _).mp h).1))⟩
  rcases p with ⟨a,ha,rfl⟩|⟨a,ha,_,rfl⟩
  · exact prod_hit t M.laws.infinity.1.1 ha
  · exact prod_hit t (M.laws.infinity.1.2 _ M.laws.infinity.1.1) ha

def Magnitude (M : ZFCModel.{0}) (S R A : M.obj) :=
  M.Map A S R ∧ ∀ z i a, M.mem z S → z = M.ordered i a → M.app A z = a

theorem SignedLine.absolute (s : SignedLine M Q R S) : ∃ A, Magnitude M S R A := by
  obtain ⟨P,r⟩ := M.relate S R (M.env Q) (fun v => ∃ i, v 0 = M.ordered i (v 1)) (by sets16410)
  change M.Rel S R P (fun z a => ∃ i, z = M.ordered i a) at r
  obtain ⟨a,m,v⟩ := ZFCModel.select r (fun z hz => by
    rcases (s _).mp hz with ⟨l,t,e⟩|⟨l,t,_,e⟩ <;> exact ⟨l,t,_,e⟩)
  refine ⟨a,m,?_⟩
  intro z i b hz k
  obtain ⟨j,h⟩ := v _ hz
  exact (ordered_inj (h.symm.trans k)).2

variable (G : GroupCode M) {σ τ d f g : M.obj}

structure SignedAction (Q R S σ τ : M.obj) : Prop where
  action : Action G S τ
  pos : ∀ a x, M.mem a R → M.mem x G.carrier →
    joinVal M τ (M.ordered M.empty a) x = joinVal M σ a x
  neg : ∀ a x, M.mem a R → a ≠ Q → M.mem x G.carrier →
    joinVal M τ (M.ordered M.one a) x = G.inverse (joinVal M σ a x)

def SignedCode (M : ZFCModel.{0}) (o k σ i z y : M.obj) :=
  ∃ b x a u, z = M.ordered b x ∧ Mult M σ a x u ∧
    ((b = M.ordered o a ∧ y = u) ∨ (b = M.ordered k a ∧ M.atPair i u y))

theorem signed_action (s : SignedLine M Q R S) (t : Action G R σ) :
    ∃ τ, SignedAction G Q R S σ τ := by
  obtain ⟨P,p⟩ := M.cartesian S G.carrier
  obtain ⟨B,r,m⟩ := t
  obtain ⟨T,l⟩ := M.relate P G.carrier (push M.empty (push M.one (push σ (M.env G.inv))))
    (fun a => SignedCode M (a 2) (a 3) (a 4) (a 5) (a 0) (a 1))
    (by unfold SignedCode Mult; sets16410)
  change M.Rel P G.carrier T (SignedCode M M.empty M.one σ G.inv) at l
  obtain ⟨τ,v,j⟩ := ZFCModel.select l (fun z hz => by
    obtain ⟨b,x,hb,hx,rfl⟩ := (p _).mp hz
    rcases (s _).mp hb with ⟨a,ha,rfl⟩|⟨a,ha,_,rfl⟩
    · obtain ⟨k,u⟩ := m.2 _ (prod_hit r ha hx)
      exact ⟨_,k,_,_,a,_,rfl,⟨_,rfl,u⟩,.inl ⟨rfl,rfl⟩⟩
    · obtain ⟨k,u⟩ := m.2 _ (prod_hit r ha hx)
      exact ⟨_,inverse_mem G k,_,_,a,_,rfl,⟨_,rfl,u⟩,.inr ⟨rfl,(G.unary.2 _ k).2⟩⟩)
  refine ⟨τ,⟨P,p,v⟩,?_,?_⟩
  · intro a x ha hx
    obtain ⟨_,_,b,u,h,⟨_,rfl,k⟩,w⟩ := j _ (prod_hit p ((s _).mpr (.inl ⟨a,ha,rfl⟩)) hx)
    obtain ⟨rfl,rfl⟩ := ordered_inj h
    rcases w with ⟨e,y⟩|⟨e,_⟩
    · obtain ⟨_,rfl⟩ := ordered_inj e
      exact y.trans (map_at m k).symm
    · exact (M.succ_ne M.empty (ordered_inj e).1.symm).elim
  · intro a x ha hq hx
    obtain ⟨_,_,b,u,h,⟨_,rfl,k⟩,w⟩ := j _ (prod_hit p ((s _).mpr (.inr ⟨a,ha,hq,rfl⟩)) hx)
    obtain ⟨rfl,rfl⟩ := ordered_inj h
    rcases w with ⟨e,_⟩|⟨e,y⟩
    · exact (M.succ_ne M.empty (ordered_inj e).1).elim
    · obtain ⟨_,rfl⟩ := ordered_inj e
      exact (map_at G.unary y).symm.trans (congrArg G.inverse (map_at m k).symm)

end IU1796.History
