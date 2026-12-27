import IU891TimedReplay
import IU892DBaireCatUnion

/-! A simultaneous first-arm bound would cover every translated
    representative. The exceptional sets of the individual tests are
    collected by a graph, then covered by one meager set using timed AD. -/
open IU823FO IU881 Classical
open IU862.Native.Bridge (bits bits_spec encode encode_binary encode_inj encode_decode
  decode decode_encode binary_iff vEncode vDecode)
open IU.SmallTests (MapTo Get HasBoth Graph Sub MeagerIn Nowhere Word Thin)
open IU821FO (OpenAt AllOpen Dense Agree InCyl Cyl)
noncomputable section
namespace IU891.Timed
universe u
attribute [local instance] structureOf
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
variable {M : Model.{u}} {a b c d f g s t r x y : M.obj} {n : N M} {u v w : Real M}

open IU891.RandomSection
open IU821FO (Borel)
variable {Γ : Type u} {A : Ctx M Γ} {L Q : Γ → M.obj} {j : Γ → N M} {R U : Γ → Real M}
variable {G H F : M.obj} {C E : Real M} {i : N M}

open IU.SmallTests (FirstGood)

def escaped (u : Real M) (E : M.obj) :=
  cut M (degrees M) (fun d => ∃ z : Real M, d = degree (join u z) ∧ ¬ M.mem (encode z) E)

theorem escaped_mem {N₀ : M.obj} : M.mem d (escaped u N₀) ↔
    ∃ z : Real M, d = degree (join u z) ∧ ¬ M.mem (encode z) N₀ := by
  have e : D (base M) (fun d => ∃ z : Real M, d = degree (join u z) ∧ ¬ M.mem (encode z) N₀) := by
    apply D.exR
    have v := RV.view (V.last (base M))
    exact ((V.root M).up.eq (V.degree (joinV (RV.const _) v))).and ((vEncode v).mem (V.const _)).neg
  rw [escaped,mem_cut _ e]
  exact ⟨And.right,fun h => ⟨(mem_degrees _).mpr (let ⟨z,e,_⟩ := h; ⟨join u z,e⟩),h⟩⟩

theorem escaped_sub (u : Real M) (N₀ : M.obj) : M.sub (escaped u N₀) (degrees M) := by
  intro d hd
  obtain ⟨z,rfl,_⟩ := escaped_mem.mp hd
  exact in_degrees _

def badAt (u C : Real M) (N₀ : M.obj) (i : N M) :=
  cut M (bits M) fun y => ¬ M.mem (encode (point u C i (decode M y))) N₀

theorem badAt_spec {N₀ : M.obj} : M.mem y (badAt u C N₀ i) ↔
    M.mem y (bits M) ∧ ¬ M.mem (encode (point u C i (decode M y))) N₀ :=
  mem_cut _ ((vEncode (pointV (RV.const u) (RV.const C) (Num.const i)
    (vDecode (V.root M)))).mem (V.const _)).neg _

theorem badAtV (u C : Real M) (N₀ : M.obj) (h : Num A j) :
    V A (fun t => badAt u C N₀ (j t)) :=
  vcut (p:=fun t y => ¬ M.mem (encode (point u C (j t) (decode M y))) N₀) (V.const _)
    ((vEncode (pointV (RV.const _) (RV.const _) h.up (vDecode (V.last _)))).mem (V.const _)).neg

theorem one_exception {N₀ : M.obj} (hx : M.mem x H)
    (h : FirstGood (test H u F i) x N₀ (bits M) M.omega) :
    MeagerIn (badAt u (assigned F x) N₀ i) (bits M) M.omega := by
  obtain ⟨b,hb,g⟩ := h
  apply hb.down
  intro y hy
  obtain ⟨a,t⟩ := (badAt_spec (y:=y)).mp hy
  by_contra m
  exact t (g y _ a ((test_eval hx a).mpr rfl) m)

theorem joint_bound (ad : AD M) (u C : Real M) (N₀ : M.obj)
    (h : ∀ i, MeagerIn (badAt u C N₀ i) (bits M) M.omega) :
    ∃ b, MeagerIn b (bits M) M.omega ∧ ∀ i, Sub (badAt u C N₀ i) b := by
  have d := badAtV u C N₀ (Num.norm (V.root M))
  have p := maps_graph (X:=M.omega) (Y:=M.power (bits M)) d
    (fun _ _ => (M.power_spec _ _).mpr (h _).1)
  have k := (map_iff.mpr p).1
  obtain ⟨b,l,f⟩ := IU.SmallTests.meager_bound_seq (zf M) (omega M) (timed_ad M ad)
    (graph_cantor M) k (by
      intro n y e
      rw [← get_read k e,rd_graph d (show M.mem n M.omega from k.domain e)]
      exact h _)
  refine ⟨b,l,fun i => f i.v _ ?_⟩
  exact get_iff.mpr ((mem_graph _ d _).mpr ⟨_,i.ok,by rw [asN_v]⟩)

theorem outside_three (l : MeagerIn a (bits M) M.omega)
    (m : MeagerIn b (bits M) M.omega) (h : MeagerIn c (bits M) M.omega) :
    ∃ z : Real M, ¬ M.mem (encode z) a ∧ ¬ M.mem (encode z) b ∧ ¬ M.mem (encode z) c := by
  obtain ⟨q,j⟩ := (zf M).join a b
  obtain ⟨r,k⟩ := (zf M).join q c
  have u := IU.SmallTests.Paste.join_meager (zf M) l m j
  have v := IU.SmallTests.Paste.join_meager (zf M) u h k
  have z : IU.SmallTests.EmptySet M.empty := M.empty_spec
  have w : Word M.empty M.omega := ⟨_,M.empty,two_binary M,(0 : N M).ok,z.map _⟩
  obtain ⟨x,hx,_,t⟩ := IU.SmallTests.cantor_baire_ZF (zf M) (omega M) (graph_cantor M) w v
  obtain ⟨y,rfl⟩ := binary_iff.mp ((bits_spec x).mp hx)
  exact ⟨y,fun p => t ((k _).mpr (.inl ((j _).mpr (.inl p)))),
    fun p => t ((k _).mpr (.inl ((j _).mpr (.inr p)))),fun p => t ((k _).mpr (.inr p))⟩

theorem obstruct (ad : AD M) {N₀ : M.obj}
    (esc : IU882.Comeager M (fun v => M.mem (read M g (IU882.cls v)) (escaped u N₀)))
    (hx : M.mem x H) (hc : goodCode g (assigned F x)) :
    ∃ i : N M, ¬ FirstGood (test H u F i) x N₀ (bits M) M.omega := by
  by_contra! hit
  obtain ⟨a,ha,cover⟩ := joint_bound ad u (assigned F x) N₀ (fun i => one_exception hx (hit i))
  obtain ⟨_,E,l,e⟩ := hc
  obtain ⟨O,d,f⟩ := esc
  have k : Dense O := by
    intro j t
    obtain ⟨z,hz⟩ := IU821FO.realize t
    obtain ⟨y,ag,r⟩ := d j (lo t) z
    exact ⟨y,hz.transfer ag,r⟩
  obtain ⟨v,p,q,r⟩ := outside_three ha (error_meager l) (error_meager k)
  have ok {U : Real M} (h : ¬ M.mem (encode v) (errorSet U)) : AllOpen U v :=
    byContradiction fun b => h (error_mem.mpr ⟨bit_mem _,by rwa [decode_encode]⟩)
  obtain ⟨w,h,t⟩ := escaped_mem.mp (f v (ok r))
  obtain ⟨i,b⟩ := captures e (ok q) h.symm
  exact p (cover i (encode v) ((badAt_spec (y:=encode v)).mpr ⟨bit_mem v,by rwa [decode_encode,b]⟩))

end IU891.Timed
