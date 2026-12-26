import IU844CantorIso
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
attribute [local instance] donorStructure
variable {z o w c b C Y q f g m x y a t d h j n i s v p D X E U F K r A T B V k ρ τ ε : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 3800000


namespace CantorIso
variable (iso : CantorIso w C c f g)
include iso

theorem decOpen (op : OpenSet w c A) (pre : Preimage f A B) : IU842.opens w C B := by
  refine ⟨fun x h => iso.dec.1.domain ((pre x).1 h).choose_spec.2,?_⟩
  intro x xb
  obtain ⟨a,aa,xa⟩ := (pre x).1 xb
  obtain ⟨n,nw,un⟩ := op.2 a aa
  refine ⟨n,nw,?_⟩
  intro y yc eq
  obtain ⟨b,yb⟩ := iso.dec.1.total yc
  exact (pre y).2 ⟨b,un b (iso.dec.2 _ _ yc yb) ((iso.prefixEq x y a b n xa yb nw).1 eq),yb⟩

theorem encOpen (op : IU842.opens w C A) (pre : Preimage g A B) : OpenSet w c B := by
  refine ⟨fun x h => iso.enc.1.domain ((pre x).1 h).choose_spec.2,?_⟩
  intro x xb
  obtain ⟨a,aa,xa⟩ := (pre x).1 xb
  obtain ⟨n,nw,un⟩ := op.2 a aa
  refine ⟨n,nw,?_⟩
  intro y yc eq
  obtain ⟨b,yb⟩ := iso.enc.1.total yc
  exact (pre y).2 ⟨b,un b (iso.enc.2 _ _ yc yb)
    ((iso.prefixEq a b x y n ((iso.inv a x).2 xa) ((iso.inv b y).2 yb) nw).2 eq),yb⟩

theorem decMap (zf : ZF M) (bor : Borel w c D) (gen : GeneratedBy w C E (IU842.opens w C)) :
    LawMap C c E D f :=
  LawMap.of_open (Op := OpenSet w c) zf gen.1 bor iso.dec
    (fun _ _ op pre => gen.2.1 _ (iso.decOpen op pre))

theorem encMap (zf : ZF M) (bor : Borel w c D) (gen : GeneratedBy w C E (IU842.opens w C)) :
    LawMap c C D E g :=
  LawMap.of_open zf bor.1 gen iso.enc (fun _ _ op pre => bor.2.1 _ (iso.encOpen op pre))

theorem forth (pre : Preimage g A B) (ac : Sub A C) : Preimage f B A := by
  intro x
  constructor
  · intro xa
    obtain ⟨y,xy⟩ := iso.dec.1.total (ac x xa)
    exact ⟨y,(pre y).2 ⟨x,xa,(iso.inv _ _).1 xy⟩,xy⟩
  · rintro ⟨y,yb,xy⟩
    exact (pre.iff_of_app iso.enc ((iso.inv x y).1 xy)).1 yb

theorem transferValue (zf : ZF M) (bor : Borel w c D)
    (gen : GeneratedBy w C E (IU842.opens w C)) (law : FiniteLaw w C E ρ)
    (push : PushLaw D f ρ m) (val : App ρ A v) :
    ∃ B, Preimage g A B ∧ App m B v := by
  obtain ⟨B,p⟩ := zf.preimage iso.enc.1 A
  have ad := law.2.1.domain val
  exact ⟨B,p,(push.2 _ _ _ ((iso.encMap zf bor gen).2 _ _ ad p)
    (iso.forth p (gen.1.2.1 A ad))).2 val⟩
end CantorIso

theorem Bridge.finiteImage (Lk : Bridge z w) (nw : n ∈ᵐ w)
    (mf : Maps f n Y) (im : Image f n X) : FiniteIn w X := by
  have dr : Internal₂ (fun a i => App f i a) := fun ha hi => FO.app (FO.const f) hi ha
  obtain ⟨g,mg,rep⟩ := Lk.zf.leastGraph Lk.hw dr X (fun x hx => by
    obtain ⟨i,hi,ix⟩ := (im x).1 hx
    exact ⟨i,Lk.zf.natSub Lk.hw nw _ hi,ix⟩)
  have inj : Injection X n := ⟨g,⟨mg.1,fun x i _ h => mf.1.domain (rep x i h)⟩,
    fun a b i h k => mf.1.unique (rep a i h) (rep b i k)⟩
  exact inj.finite Lk.zf Lk.hw nw


end IU844
