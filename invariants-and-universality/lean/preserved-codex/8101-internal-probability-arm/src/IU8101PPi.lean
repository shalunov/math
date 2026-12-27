import IU8101PFinite
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

/- Countable product extension of IU8101BorelDef, IU8101Forward and IU8101ProductOpen. -/
def PiAlgebra (M : Model.{u}) (X Dm I W : M.obj) :=
  let Y := Part M X I
  let has := fun E => M.sub E Y ∧ M.mem E W
  (∀ E, M.sub E Y → AllPt M Y (fun x => M.mem x E → ∃ n : N M,
      AllPt M Y (fun y => (∀ i : N M, M.mem i.v I → i < n →
        Close M (read M Dm i.v) n (read M x i.v) (read M y i.v)) → M.mem y E)) → M.mem E W) ∧
  (∀ E, has E → ∀ H, M.sub H Y → AllPt M Y (fun x => M.mem x H ↔ ¬ M.mem x E) → M.mem H W) ∧
  (∀ E H, has E → has H → ∀ K, M.sub K Y →
      AllPt M Y (fun x => M.mem x K ↔ M.mem x E ∧ M.mem x H) → M.mem K W) ∧
  (∀ G, (∀ i : N M, has (read M G i.v)) → ∀ E, M.sub E Y →
      AllPt M Y (fun x => M.mem x E ↔ ∃ i : N M, M.mem x (read M G i.v)) → M.mem E W)

theorem piAlgebra_iff (M : Model.{u}) (X Dm I W : M.obj) :
    PiAlgebra M X Dm I W ↔ (piChart M X Dm I).Sigma W :=
  ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h => ⟨h.opens,h.negate,h.inter,h.union⟩⟩

theorem piAlgebraD (X Dm : M.obj) {I W : Γ → M.obj} (a : V A I) (w : V A W) :
    D A (fun z => PiAlgebra M X Dm (I z) (W z)) := by
  unfold PiAlgebra
  dsimp only
  unfold Sets.sub Close Sets.atPair
  repeat' first | with_reducible apply allPtD | with_reducible apply partV | fo2

theorem piBorelD (X Dm : M.obj) {I : Γ → M.obj} {P : Γ → M.obj → Prop}
    (a : V A I) (d : D A.up.up.up (fun z => P z.1.1.1 z.2)) :
    D A (fun z => (piChart M X Dm (I z)).Borel (fun x => P z x.val)) := by
  let B (z : Γ) := piChart M X Dm (I z)
  have k : D A (fun z => ∀ S, PiAlgebra M X Dm (I z) S →
      ∃ E, (M.sub E (Part M X (I z)) ∧ M.mem E S) ∧
        AllPt M (Part M X (I z)) (fun x => M.mem x E ↔ P z x)) := by
    apply D.all
    apply D.imp (piAlgebraD _ _ a.up (V.last _))
    apply D.ex
    apply D.and
    · unfold Sets.sub
      repeat' first | with_reducible apply partV | fo1
    apply allPtD (partV X a.up.up)
    exact ((V.last _).mem (V.last _).up).iff d
  exact k.congr fun _ => ⟨fun h S σ => h S ((piAlgebra_iff _ _ _ _ _).mpr σ),
    fun h S σ => h S ((piAlgebra_iff _ _ _ _ _).mp σ)⟩

def piBallBox (M : Model.{u}) (Dm C I x : M.obj) (k : N M) :=
  ∀ i : N M, M.mem i.v I → i < lo k → Close M (read M Dm i.v) (lo k)
    (read M x i.v) (read M (read M C i.v) (look (hi k) i).v)

def piContained (M : Model.{u}) (X Dm C I U : M.obj) (k : N M) :=
  ∀ x, M.mem x (Part M X I) → piBallBox M Dm C I x k → M.mem x U

def piBoxBits (M : Model.{u}) (I r : M.obj) (k : N M) :=
  ∀ i : N M, M.mem i.v I → i < lo k → M.mem (cp i (cp (lo k) (look (hi k) i))).v r

theorem pibox_d (I : M.obj) {r : Γ → M.obj} {k : Γ → N M} (v : V A r) (n : Num A k) :
    D A (fun a => piBoxBits M I (r a) (k a)) := by
  apply D.allN
  let i := Num.norm (V.last A)
  exact (i.v.mem (V.const I)).imp ((i.lt n.up.lo).imp ((i.cp (n.up.lo.cp (n.up.hi.look i))).v.mem v.up))

theorem picontained_d (X Dm C I U : M.obj) {k : Γ → N M} (n : Num A k) :
    D A (fun a => piContained M X Dm C I U (k a)) := by
  unfold piContained piBallBox Close Sets.atPair
  repeat' first | with_reducible apply Num.look | fo2

theorem pibox_test {B : Chart M} {f : M.obj → M.obj} (s : Stream B f) (I : M.obj) (k : N M) :
    Test B (fun z => piBoxBits M I (f z) k) := by
  unfold piBoxBits
  apply test_all
  · exact fun n v => (n.v.mem (V.const I)).imp ((n.lt (Num.const (lo k))).imp ((n.cp ((Num.const (lo k)).cp
      ((Num.const (hi k)).look n))).v.mem (s.defn v)))
  exact fun _ => (test_const _ _).imp ((test_const _ _).imp (s.bits _))

theorem pibox_packed (M : Model.{u}) (Dm C I x : M.obj) (k : N M) :
    piBoxBits M I (pack M Dm C I x) k ↔ piBallBox M Dm C I x k := by
  apply forall_congr'
  intro i
  constructor <;> intro h u l <;> specialize h u l
  · rwa [← slice_bit,slice_pack _ _ _ _ _ u,code_bit] at h
  · rwa [← slice_bit,slice_pack _ _ _ _ _ u,code_bit]

variable {X Dm C R I U x : M.obj} {n : N M}

theorem pibox_neighborhood (p : Codes M X Dm C R)
    (o : (piChart M X Dm I).IsOpen ((piChart M X Dm I).test U))
    (hx : M.mem x (Part M X I)) :
    M.mem x U ↔ ∃ k : N M, piContained M X Dm C I U k ∧ piBoxBits M I (pack M Dm C I x) k := by
  constructor
  · intro b
    obtain ⟨m,l⟩ := o ⟨x,hx⟩ b
    let F := fun i : N M => index M (code M (read M Dm i.v)
      (read M C i.v) (read M x i.v)) (S m)
    have t : Inside F := by
      apply graph_exists
      let i := (Num.norm (V.root M)).v
      exact indexN (codeV ((V.const _).rd i) ((V.const _).rd i) ((V.const _).rd i)) (Num.const _)
    let k := cp (S m) (IU823FO.tab (S m) F)
    have e : lo k = S m := lo_cp _ _
    have c : piBallBox M Dm C I x k := by
      intro i hi il
      rw [e] at il
      have b' := ((mem_part _ _ _ _).mp hx).2 _ hi
      have hit := hit_code (p.atCoord i) b'
      unfold k
      rw [hi_cp,lo_cp,look_tab t il]
      exact (code_bit _ _ _ _ _ _).mp (chosen_at hit (S m)).1
    refine ⟨k,?_,(pibox_packed _ _ _ _ _ _).mpr c⟩
    intro y hy r
    apply l ⟨y,hy⟩
    intro i hi il
    have v : i < lo k := by rw [e]; exact ltS.mpr (Or.inr il)
    have t₁ := c i hi v
    have t₂ := r i hi v
    rw [e] at t₁ t₂
    exact (p.atCoord i).dense.2.2.2.2 m _ _ _
      (((mem_part _ _ _ _).mp hx).2 _ hi) (((mem_part _ _ _ _).mp hy).2 _ hi)
      ((p.atCoord i).dense.2.1 _) t₁ t₂
  · rintro ⟨k,c,h⟩
    exact c x hx ((pibox_packed _ _ _ _ _ _).mp h)

theorem pi_stream (p : Codes M X Dm C R) (I : M.obj) :
    Stream (piChart M X Dm I) (pack M Dm C I) := by
  refine ⟨fun v => packV (V.const _) (V.const _) (V.const _) v,
    fun x => (packed M Dm C I x.val).sub,fun k => ?_⟩
  have v := packV (V.const Dm) (V.const C) (V.const I) (V.root M)
  apply test_open ((V.const k.v).mem v)
  intro x h
  let i := lo k
  have w := (pack_bit _ _ _ _ _ _).mp h
  have b := (mem_code _ _ _ _ _).mp w.2
  rw [asN_v] at b
  have d := p.atCoord i
  have hx := ((mem_part _ _ _ _).mp x.property).2 _ w.1
  obtain ⟨m,u⟩ := ball_open d.dist hx (d.dense.2.1 (hi (hi k))) b.2
  refine ⟨plus (S i) m,fun y g => (pack_bit _ _ _ _ _ _).mpr ⟨w.1,?_⟩⟩
  rw [mem_code,asN_v]
  have hy := ((mem_part _ _ _ _).mp y.property).2 _ w.1
  exact ⟨(hi k).ok,u _ hy (d.dist.antitone hx hy (leQ _ _) (g i w.1 (Sle.mp (leP _ _))))⟩

end IU8101.FO.Probability
