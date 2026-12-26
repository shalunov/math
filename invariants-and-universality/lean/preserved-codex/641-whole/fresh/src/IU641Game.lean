import IU641Hit
/-! Internal uniformization for the E₁ image of a full quotient copy.
Both players' real codes are interleavings of entire grids. -/
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

open InvariantsUniversality.Chapter6
namespace TailLift
variable {s : Fn M} {R I x y B : M.obj}

def unpack (M : Model.{u}) (x : M.obj) := pick M.empty (IsSeq (channel M x))

theorem unpackV {x : Γ → M.obj} (h : V A x) : V A (fun a => unpack M (x a)) := by
  unfold unpack
  apply V.pick (V.const _)
  unfold IsSeq
  repeat' first | with_reducible apply channelV | fo2

theorem unpackSeq (M : Model.{u}) (x : M.obj) : IsSeq (channel M x) (unpack M x) := by
  apply pick_set
  exact seq_exists (channelV (V.const _) (by fo))

theorem unpack_grid (M : Model.{u}) (x : M.obj) : M.mem (unpack M x) (grid M) := by
  apply (space_spec _ _ _).mpr
  have e := unpackSeq M x
  refine ⟨fun z => (e _).trans (by simp only [seq_read e]),?_⟩
  intro i; rw [seq_read e]
  exact (M.power_spec _ _).mpr fun _ h => ((channel_mem _ _ _ _).mp h).1

theorem unpack_bit (M : Model.{u}) (x : M.obj) (i j : N M) :
    digit M (unpack M x) i j ↔ M.mem (cp i j).v x := by
  rw [digit,seq_read (unpackSeq _ _),channel_mem,and_iff_right j.ok,asN_v]

def pack (M : Model.{u}) (x : M.obj) := pick M.empty fun a =>
  ∀ t, M.mem t a ↔ M.mem t M.omega ∧ digit M x (lo (asN M t)) (hi (asN M t))

theorem packV {x : Γ → M.obj} (h : V A x) : V A (fun a => pack M (x a)) := by
  unfold pack digit
  apply V.pick (V.const _)
  fd

theorem pack_mem (M : Model.{u}) (x t : M.obj) :
    M.mem t (pack M x) ↔ M.mem t M.omega ∧ digit M x (lo (asN M t)) (hi (asN M t)) := by
  apply pick_set
  apply sep
  unfold digit; fd

theorem pack_real (M : Model.{u}) (x : M.obj) : M.mem (pack M x) (cantor M) :=
  (M.power_spec _ _).mpr fun _ h => ((pack_mem _ _ _).mp h).1

theorem pack_bit (M : Model.{u}) (x : M.obj) (i j : N M) :
    M.mem (cp i j).v (pack M x) ↔ digit M x i j := by
  rw [pack_mem,and_iff_right (cp i j).ok,asN_v,lo_cp,hi_cp]

theorem unpack_pack (hx : M.mem x (grid M)) : unpack M (pack M x) = x :=
  Bands.grid_bits (unpack_grid _ _) hx fun i j => (unpack_bit _ _ i j).trans (pack_bit _ _ i j)

def codeClass (M : Model.{u}) (x : Real M) := cls1 M (unpack M x.v)
def Win (I : M.obj) (s : Fn M) := Inside s ∧ ∀ p q : Fn M, Inside p → Inside q →
  (∀ n, q n = s (cp (cp n (history p q n)) (p n))) →
    codeClass M (witness q) = read M I (codeClass M (input p q))

theorem badD (I : M.obj) {p q : Γ → Fn M} (hp : FnV A p) (hq : FnV A q) :
    D A (fun a => codeClass M (witness (q a)) ≠ read M I (codeClass M (input (p a) (q a)))) :=
  ((cls1V (unpackV hq.response.tape.v)).eq
    ((V.const I).rd (cls1V (unpackV (hp.stream hq).tape.v)))).neg

theorem win (ad : AD M) (sb : M.sub B (X1 M)) (b : Bijection M I (X1 M) B) :
    ∃ s, Win I (M:=M) s := by
  let T := M.power (M.power (M.power M.omega))
  let miss (z) := ∃ f g, z = M.ordered f g ∧ Graph (val M f) f ∧ Graph (val M g) g ∧
    codeClass M (witness (val M g)) ≠ read M I (codeClass M (input (val M f) (val M g)))
  have dm : D (base M) miss := by
    unfold miss
    repeat' first | with_reducible apply badD I | fo3
  obtain ⟨W,w⟩ := sep (M.power (M.power T)) dm
  have plays (z) (hz : M.mem z W) : ∃ p q, pairPlay (M:=M) p q z := by
    obtain ⟨f,g,e,h,k,_⟩ := ((w _).mp hz).2
    exact ⟨_,_,f,g,h,k,e⟩
  rcases ad W plays with ⟨s,hs,a⟩|⟨s,hs,a⟩
  · let c := codeClass M (Fusion.common s)
    have hc : M.mem c (X1 M) := (X1_spec M _).mpr ⟨_,unpack_grid _ _,rfl⟩
    obtain ⟨x,hx,e⟩ := (X1_spec M _).mp (sb _ (bij_val b hc).1)
    let t : Real M := ⟨_,(M.power_spec _ _).mp (pack_real M x)⟩
    obtain ⟨z,⟨f,g,h,k,rfl⟩,u⟩ := (a _ _ (Fusion.first_in hs (bitIn t))
      (Fusion.second_in hs (bitIn t)) (fun n => by simpa using Fusion.follows hs (bitIn t) n)).mpr trivial
    obtain ⟨f',g',eq,_,_,bad⟩ := ((w _).mp u).2
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) eq
    rw [h.fun_eq,k.fun_eq,Fusion.given hs,Fusion.fused hs (bitIn t)] at bad
    exfalso
    apply bad
    change cls1 M (unpack M (pack M x)) = read M I c
    rw [unpack_pack hx,e]
  · refine ⟨s,hs,?_⟩
    intro p q hp hq e
    apply Classical.byContradiction
    intro bad
    apply (a p q hp hq (fun n => by simpa using e n)).mp
    obtain ⟨f,h⟩ := hp
    obtain ⟨g,k⟩ := hq
    refine ⟨_,⟨_,_,h,k,rfl⟩,(w _).mpr ⟨?_,f,g,rfl,by rwa [h.fun_eq],by rwa [k.fun_eq],
      by rwa [h.fun_eq,k.fun_eq]⟩⟩
    have hf : M.mem f T := graph_bound h
    have hg : M.mem g T := graph_bound k
    apply (M.power_spec _ _).mpr
    intro x hx
    rcases (M.pair_spec _ _ _).mp hx with rfl|rfl <;> apply (M.power_spec _ _).mpr <;>
      intro y hy <;> rcases (M.pair_spec _ _ _).mp hy with rfl|rfl <;> assumption

end TailLift
end IU641.FO
