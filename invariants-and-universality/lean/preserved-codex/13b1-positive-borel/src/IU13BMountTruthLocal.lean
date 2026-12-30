import IU13BMountTruthStep
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

namespace Calculus
open HullCode
variable {f h b c d t' I' T' : M.obj}

def ReadSet (M : ZFCModel.{0}) (P V E : M.obj) (a : M.obj → Prop) :=
  ∀ s, M.mem s P → (M.mem s E ↔ M.mem s V ∧ a s)

def SubIn (M : ZFCModel.{0}) (P D V : M.obj) :=
  ∀ s, M.mem s P → M.mem s D → M.mem s V

theorem sub_iff (p : M.isTrans P) (dp : M.mem D P) : SubIn M P D V ↔ M.sub D V :=
  ⟨fun a s d => a s (p _ dp s d) d,fun a s _ => a s⟩

theorem read_iff (p : M.isTrans P) (vp : M.mem V P) (ep : M.mem E P)
    {a b : M.obj → Prop} (q : ∀ s, M.mem s V → (a s ↔ b s)) :
    ReadSet M P V E a ↔ ∀ s, M.mem s E ↔ M.mem s V ∧ b s := by
  constructor
  · intro z s
    constructor
    · intro e
      obtain ⟨v,t⟩ := (z s (p _ ep _ e)).mp e
      exact ⟨v,(q _ v).mp t⟩
    rintro ⟨v,t⟩
    exact (z s (p _ vp _ v)).mpr ⟨v,(q _ v).mpr t⟩
  exact fun z s _ => (z s).trans (and_congr_right fun v => (q s v).symm)

def AtRow (M : ZFCModel.{0}) (P i j : M.obj) (z : Prop) (s : M.obj) :=
  ∃ x, M.mem x P ∧ ∃ y, M.mem y P ∧ graphIn M P s i x ∧ graphIn M P s j y ∧
    ((z ∧ x = y) ∨ (¬ z ∧ M.mem x y))

theorem atRow_iff (p : M.isTrans P) (ap : M.mem A P) (vp : M.mem V P) (ep : M.mem E P)
    (c : codes M n A V) (u : M.mem i n) (v : M.mem j n) {z : Prop} :
    ReadSet M P V E (AtRow M P i j z) ↔ atom M V E i j z := by
  apply read_iff p vp ep
  intro s sv
  have sp := p _ vp _ sv
  have m := (c _).mp sv
  have ip := arg_left p sp (m.2 _ u).2
  have jp := arg_left p sp (m.2 _ v).2
  have x := p _ ap _ (m.2 _ u).1
  have y := p _ ap _ (m.2 _ v).1
  constructor
  · rintro ⟨_,a,_,b,k,l,t⟩
    rwa [map_at m ((graphIn_iff p sp ip a).mp k),map_at m ((graphIn_iff p sp jp b).mp l)]
  exact fun t => ⟨_,x,_,y,(graphIn_iff p sp ip x).mpr (m.2 _ u).2,
    (graphIn_iff p sp jp y).mpr (m.2 _ v).2,t⟩
end Calculus
end IU13B1.Neeman
