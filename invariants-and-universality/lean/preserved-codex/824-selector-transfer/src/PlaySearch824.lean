import Controls824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410
namespace Brief824.Game
open Indexed UnionCode Approx Syntax
universe u v
variable {M : Sets.{u}} {N : Sets.{v}} (h : ZF M)

variable {U W E s x p q d f X Y Z r : M.obj} {side : Bool}

def defeat (W E p d x r s : M.obj) (side : Bool) :=
  I M d r r ∧ (I M p x r ↔ (!side) = true) ∧
    (onBit M s (zero h) ↔ side = true) ∧ follows h W E s x side

theorem play_iff (w : works M W) (rx : real M x) (a : readings h U p d x r s) :
    Layer.cover (row h) (pins h W E side true) (pins h W E side false) (Holds M U) ↔
      defeat h W E p d x r s side := by
  constructor
  · intro m
    obtain ⟨l,_,t⟩ := m (zero h)
    have g := (req h _).mp t
    refine ⟨a.2.2.2.mp ((g _ true (.inl (.inr (.inr ⟨rfl,rfl⟩)))).mpr rfl),
      a.2.2.1.symm.trans (g _ (!side) (.inl (.inl ⟨rfl,rfl⟩))),
      (a.2.1 _).symm.trans (g _ side (.inl (.inr (.inl ⟨rfl,rfl⟩)))),?_⟩
    intro n own k hk
    obtain ⟨_,⟨v,rfl⟩,t⟩ := m n
    have g' := (req h _).mp t
    have pref : ∀ i : O M, (M.mem i.val n.val ∨ i = n) → (Arc M W v i ↔ onBit M x i) := by
      intro i u
      exact Iff.symm (sign_rule fun b e => (a.1 i).symm.trans
        (g' _ b (.inr (.inl ⟨i,rfl,(bit_pair h ..).mpr ⟨u,e⟩⟩))))
    have prefixN : Run.pattern M W n.val v.val x :=
      fun i u => pref ⟨i,h.lt_nat n.property u⟩ (.inl u)
    refine Iff.trans (sign_rule ?_) (pref n (.inr rfl))
    intro b e
    exact (a.2.1 _).symm.trans (g' _ b (.inr (.inr ⟨_,rfl,(ans_pair h ..).mpr
      ⟨own,e,k,(lead_iff prefixN).mpr hk,rfl⟩⟩)))
  · rintro ⟨dom,loss,sel,play⟩ n
    obtain ⟨l,t,b⟩ := prefix_exists h w rx (h.succ_nat n.property)
    let v : O M := ⟨l,t⟩
    have pref := (pattern_iff h n v).mp b
    have prefixN : Run.pattern M W n.val v.val x :=
      fun i u => pref ⟨i,h.lt_nat n.property u⟩ (.inl u)
    refine ⟨pair h n v,⟨v,rfl⟩,(req h _).mpr ?_⟩
    intro i c pi
    rcases pi with u|⟨j,rfl,t⟩|⟨j,rfl,t⟩
    · rcases u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact a.2.2.1.trans loss
      · exact (a.2.1 _).trans sel
      · exact iff_of_true (a.2.2.2.mpr dom) rfl
    · obtain ⟨u,e⟩ := (bit_pair h ..).mp t
      exact (a.1 _).trans ((pref j u).symm.trans e)
    · obtain ⟨own,e,k,g,rfl⟩ := (ans_pair h ..).mp t
      exact (a.2.1 _).trans ((play n own k ((lead_iff prefixN).mp g)).trans
        ((pref n (.inr rfl)).symm.trans e))
end Brief824.Game
