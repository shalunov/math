import IU891UniformSection

/-! The table on an earlier large set is evaluated at the last move.
    This is one internal map on all histories, with the total reader
    supplying the value away from selected codes. -/
open IU823FO IU881 Classical
open IU862.Native.Bridge (bits bits_spec encode encode_binary encode_decode
  decode decode_encode binary_iff vEncode vDecode)
open IU.SmallTests (MapTo Get Sub BorelSet Probability Large Child Miss Small PowerOf)
open IU821FO (AllOpen Dense Borel Rel)
open IU891.Ordered
open IU891.RandomSection (eval eval_rel)
noncomputable section
namespace IU891.Timed.Uniform
universe u
attribute [local instance] IU891.Timed.structureOf
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
variable {M : Model.{u}} {X Y U P O A B R L H F G x y z b c s t p q e a μ : M.obj}
variable {n i k m : N M} {W T : Word M} {u v r C E : Real M}
variable {Γ : Type u} {Δ : Ctx M Γ} {f g h : Γ → M.obj} {d j : Γ → N M}

def chosen (P : M.obj) (i : N M) (A R : M.obj) :=
  ∃ L B, MapTo L (histories i) (bits M) ∧ Large P i.v B (bits M) M.omega ∧
    ∀ x, MapTo x i.v (bits M) → M.mem x B → M.mem x A ∧ Get R x (read M L x)

def uniformAt (P : M.obj) (i : N M) :=
  ∀ A R, Large P i.v A (bits M) M.omega → TotalOn i A R → chosen P i A R

def combine (L : M.obj) (i : N M) (z : M.obj) :=
  answer (read M L (trunc i z)) (read M z i.v)

theorem combineV (L : M.obj) (i : N M) (v : V Δ f) :
    V Δ (fun t => combine L i (f t)) :=
  answerV ((V.const L).rd (truncV (Num.const i) v)) (v.rd (V.const _))

def glued (L : M.obj) (i : N M) := graphOn M (histories (S i)) (combine L i)

theorem glued_map (L : M.obj) (i : N M) :
    MapTo (glued L i) (histories (S i)) (bits M) :=
  map_iff.mpr (maps_graph (combineV L i (V.root M)) fun _ _ => answer_bit _ _)

theorem glued_read (L : M.obj) (hz : MapTo z (S i).v (bits M)) :
    read M (glued L i) z = combine L i z :=
  rd_graph (combineV L i (V.root M)) (member.mpr hz)

def winners (A R L : M.obj) (i : N M) :=
  cut M A fun z => Get R z (combine L i z)

theorem winners_mem : M.mem z (winners A R L i) ↔ M.mem z A ∧ Get R z (combine L i z) := by
  unfold winners
  simp only [get_iff]
  exact mem_cut _ (((V.root M).ord (combineV L i (V.root M))).mem (V.const R)) _

theorem glue_step (hx : MapTo x i.v (bits M))
    (h : IU.SmallTests.Step P (event A R i (read M L x)) x i.v (bits M) M.omega) :
    IU.SmallTests.Step P (winners A R L i) x i.v (bits M) M.omega := by
  apply h.mono (zf M)
  intro y z hz a
  have t : M.mem z (event A R i (read M L x)) := a
  have eq := (child_data hx hz).2.2.2.1
  change M.mem z (winners A R L i)
  rw [winners_mem,combine,eq]
  exact event_mem.mp t

theorem successor (ad : AD M) (hm : IU822Internal.fairCoin μ)
    (ih : uniformAt (schedule W n μ) i) : uniformAt (schedule W n μ) (S i) := by
  intro A R large total
  let P := schedule W n μ
  obtain ⟨B,hB⟩ := (zf M).lastStep P A i.v (bits M) M.omega
  have lb := (IU.SmallTests.large_succ (zf M) (omega M) i.ok (succ i) hB).mp large
  obtain ⟨Y,hy⟩ := earlier_relation P A R i
  have all : TotalOn i B Y := by
    intro x hx b
    obtain ⟨c,hc,step⟩ := last_code ad hm hx total ((hB x hx).mp b)
    exact ⟨c,(code_mem.mp hc).1,(hy x c hx).mpr ⟨hc,step⟩⟩
  obtain ⟨L,D,_,ld,f⟩ := ih B Y lb all
  refine ⟨glued L i,winners A R L i,glued_map L i,?_,fun z hz a => ?_⟩
  · obtain ⟨U,u⟩ := (zf M).lastStep P (winners A R L i) i.v (bits M) M.omega
    apply (IU.SmallTests.large_succ (zf M) (omega M) i.ok (succ i) u).mpr
    apply IU.SmallTests.large_mono (zf M) (omega M) i.ok ld
    intro x hx d
    have code := (hy x _ hx).mp (f x hx d).2
    exact (u x hx).mpr (glue_step hx code.2)
  · rw [glued_read L hz]
    exact winners_mem.mp a

theorem zero (P : M.obj) : uniformAt P (0 : N M) := by
  intro A R large total
  have e : IU.SmallTests.EmptySet (0 : N M).v := M.empty_spec
  have a : M.mem M.empty A := (IU.SmallTests.large_empty (zf M) e).mp large
  obtain ⟨y,hy,g⟩ := total M.empty (e.map _) a
  let v : V (base M) (fun _ => y) := V.const _
  refine ⟨graphOn M (histories 0) (fun _ => y),A,
    map_iff.mpr (maps_graph v (fun _ _ => hy)),large,fun x hx h => ⟨h,?_⟩⟩
  rw [rd_graph v (member.mpr hx)]
  have ex : x = M.empty := empty_eq M (fun t ht => by
    obtain ⟨j,_,hj,_⟩ := hx.1.1 t ht
    exact e j hj)
  rwa [ex]

end IU891.Timed.Uniform
