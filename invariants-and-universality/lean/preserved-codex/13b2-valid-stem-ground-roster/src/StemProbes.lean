import StemRoster
/-! An observation records the stem and the answer to a finite-prefix
query about the hand. Width zero marks the stem even on an empty hand. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.StemCode
variable {V : ZFCModel.{0}}

variable {H K W T B s t n u q z : V.obj}

def Hit (V : ZFCModel.{0}) (zero H n u : V.obj) :=
  n = zero ∨ ∃ x, V.mem x H ∧ MatchesWord V x u n

def Probe (V : ZFCModel.{0}) (zero q z : V.obj) :=
  ∃ s H n u w, q = V.ordered s H ∧ z = V.ordered s w ∧ w = V.ordered n u ∧
    Hit V zero H n u

theorem dProbe (V : ZFCModel.{0}) (e a b : Nat) :
    V.D (fun x => Probe V (x e) (x a) (x b)) := by
  unfold Probe Hit MatchesWord
  int16410

theorem probe_pair :
    Probe V V.empty (V.ordered s H) (V.ordered t (V.ordered n u)) ↔
      s = t ∧ Hit V V.empty H n u := by
  constructor
  · rintro ⟨a,h,k,v,w,b,c,e,p⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) b
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) c
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact ⟨rfl,p⟩
  · rintro ⟨rfl,p⟩
    exact ⟨_,_,_,_,_,rfl,rfl,rfl,p⟩

theorem hand_sub {A : Stock V} (a : V.mem H A.hands) (b : V.mem K A.hands)
    (w : Words V W)
    (test : ∀ n u, V.mem n V.omega → V.mem u W →
      Hit V V.empty H n u → Hit V V.empty K n u) : V.sub H K := by
  obtain ⟨sub,fin⟩ := (A.handsets _).mp (merge_family A.handsets a b)
  obtain ⟨k,hk,p⟩ := separate fin sub
  have o := V.laws.infinity.1.2 k hk
  intro x hx
  obtain ⟨u,_,c,f⟩ := restrict_real V x _ o
  rcases test _ _ o ((w _).mpr ⟨_,o,c⟩) (.inr ⟨x,hx,f⟩) with e | ⟨y,hy,g⟩
  · exact (V.succ_ne _ e).elim
  have eq : x = y := by
    refine p _ _ ((union_iff _ _ _ _).mpr (.inl hx)) ((union_iff _ _ _ _).mpr (.inr hy)) ?_
    intro j hj
    have h := (V.mem_succ _ _).mpr (.inl hj)
    exact (f j h).trans (g j h).symm
  exact eq.symm ▸ hy

def Probes (V : ZFCModel.{0}) (T W B : V.obj) :=
  ∀ s n u, V.mem s T → V.mem n V.omega → V.mem u W →
    V.mem (V.ordered s (V.ordered n u)) B

theorem probes_exist (t : Count V T) (w : Count V W) :
    ∃ B, Probes V T W B ∧ Count V B := by
  obtain ⟨E,e⟩ := V.cartesian V.omega W
  obtain ⟨B,b⟩ := V.cartesian T E
  exact ⟨B,fun _ _ _ i j k => (b _).mpr ⟨_,_,i,(e _).mpr ⟨_,_,j,k,rfl⟩,rfl⟩,
    count_product b t (count_product e (V.refl_bound _) w)⟩

theorem distinguish {A : Stock V} (a : PairOK A s H) (b : PairOK A t K)
    (v : ValidStems A T) (w : Words V W) (p : Probes V T W B)
    (same : ∀ z, V.mem z B →
      (Probe V V.empty (V.ordered s H) z ↔ Probe V V.empty (V.ordered t K) z)) :
    V.ordered s H = V.ordered t K := by
  have h := (v _).mpr ⟨a.1,a.2.2⟩
  have o := V.laws.infinity.1.1
  have e : V.mem V.empty W := (w _).mpr ⟨_,o,fun _ u => u⟩
  have r := (same _ (p _ _ _ h o e)).mp (probe_pair.mpr ⟨rfl,.inl rfl⟩)
  obtain ⟨rfl,_⟩ := probe_pair.mp r
  have tests (n u) (hn : V.mem n V.omega) (hu : V.mem u W) :
      Hit V V.empty H n u ↔ Hit V V.empty K n u := by
    have l := same _ (p _ _ _ h hn hu)
    exact ⟨fun f => (probe_pair.mp (l.mp (probe_pair.mpr ⟨rfl,f⟩))).2,
      fun f => (probe_pair.mp (l.mpr (probe_pair.mpr ⟨rfl,f⟩))).2⟩
  have l := hand_sub (A := A) a.2.1 b.2.1 w (fun n u j k => (tests n u j k).mp)
  have r' := hand_sub (A := A) b.2.1 a.2.1 w (fun n u j k => (tests n u j k).mpr)
  exact congrArg (V.ordered t) (V.laws.ext _ _ (fun x => ⟨l x,r' x⟩))

end IU13B2.Dyadic.StemCode
