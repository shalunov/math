import IU891BudgetLevel

/-! The increasing exhaustion is one graph on the model's entire omega.
    At stage m every hit of length at most k+m is visible. -/
open IU823FO IU881 Classical
open IU881.Freeze IU881.Shift
open IU862.Native.Bridge (bits bits_spec encode encode_binary encode_decode
  decode decode_encode binary_iff vDecode)
open IU.SmallTests (MapTo Get Sub BorelSet Borels Probability PositiveAt OuterNull
  Cylinder DisjointIn JoinSet)
open IU821FO (pow pow_pos stretch)
noncomputable section
namespace IU891.Timed.Budget
universe u
attribute [local instance] IU891.Timed.structureOf
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5400
variable {M : Model.{u}} {X Y O a b c d f g s t r w x y μ : M.obj}
variable {n i j k l m : N M} {z : Real M}
variable {Γ : Type u} {A : Ctx M Γ} {L Q : Γ → M.obj} {p q : Γ → N M}


theorem stageV (O : M.obj) (hn : Num A p) : V A (fun t => stage O (p t)) :=
  cellsV hn (vcut (p:=fun t w => seen M O w (p t)) (vpow hn.v)
    (seenD (V.const _) (V.last _) hn.up))

theorem stage_mem : M.mem x (stage O n) ↔
    M.mem x (bits M) ∧ ∃ i : N M, i ≤ n ∧ hit M O (decode M x).v i := by
  rw [stage,cells_mem,level_mem]
  have h := pre_same n (decode M x).v
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨_,i,le,e⟩
    exact ⟨i,le,(h.mono le).carry e⟩
  · rintro ⟨i,le,e⟩
    exact ⟨(pre_ext n _).1,i,le,(h.mono le).rev.carry e⟩

theorem stage_mono (O : M.obj) (le : n ≤ m) : M.sub (stage O n) (stage O m) := by
  intro x hx
  obtain ⟨a,i,l,e⟩ := stage_mem.mp hx
  exact stage_mem.mpr ⟨a,i,ll l le,e⟩

theorem exhaustion (hm : IU822Internal.fairCoin μ) (e : budget M O k) :
    ∃ U, BorelSet U (bits M) M.omega ∧
      (∀ m : N M, M.sub (stage O (plus k m)) U) ∧
      ¬ PositiveAt μ U (1 : N M).v (pow k).v := by
  obtain ⟨s,hs,_,_,_,_,_,lim⟩ := as_probability (graph_cantor M) hm.1
  let F := graphOn M M.omega (fun m => stage O (plus k (asN M m)))
  have d := stageV O ((Num.const k).add (Num.norm (V.root M)))
  have hf : MapTo F M.omega s := map_iff.mpr (maps_graph d
    (fun _ _ => (hs _).mpr (stage_bound hm e _).1))
  have g (m : N M) : Get F m.v (stage O (plus k m)) := by
    apply get_iff.mpr
    exact (mem_graph M.omega d _).mpr ⟨m.v,m.ok,by rw [asN_v]⟩
  have inc : IU.SmallTests.Increasing F := by
    intro i j a b l ha hb
    let p : N M := ⟨i,hf.1.domain ha⟩
    let q : N M := ⟨j,hf.1.domain hb⟩
    rw [hf.single ha (g p),hf.single hb (g q)]
    exact stage_mono O (monoR k (le_of_lt (show p < q from l)))
  obtain ⟨U,u⟩ := (zf M).collect hf.1
  refine ⟨U,BorelSet.seq u hf.1 (fun _ a ha => (hs a).mp (hf.range ha)),
    fun m x hx => (u x).mpr ⟨_,_,m.ok,g m,hx⟩,?_⟩
  intro high
  obtain ⟨i,a,ha,pa⟩ := (lim F U _ _ hf inc u
    ⟨(1 : N M).ok,(pow k).ok,(0 : N M).v,pow_pos k⟩).mp high
  let m : N M := ⟨i,hf.1.domain ha⟩
  rw [hf.single ha (g m)] at pa
  exact (stage_bound hm e m).2 pa

theorem cover (hm : IU822Internal.fairCoin μ) (sub : M.sub b (bits M))
    (h : Fair M (fun z => ¬ M.mem (encode z) b)) (k : N M) :
    ∃ U, BorelSet U (bits M) M.omega ∧ M.sub b U ∧
      ¬ PositiveAt μ U (1 : N M).v (pow k).v := by
  obtain ⟨O,e,c⟩ := h k
  obtain ⟨U,u,g,bound⟩ := exhaustion hm e
  refine ⟨U,u,fun x hx => ?_,bound⟩
  have t := sub x hx
  have a : M.mem (encode (decode M x)) b := by
    rw [encode_decode ((bits_spec x).mp t)]
    exact hx
  obtain ⟨i,l⟩ := c (decode M x) (fun neg => neg a)
  exact g i x (stage_mem.mpr ⟨t,i,leQ k i,l⟩)

end IU891.Timed.Budget
