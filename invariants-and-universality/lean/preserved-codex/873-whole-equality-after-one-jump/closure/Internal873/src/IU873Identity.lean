import IU873Low
import IU873Restriction
/-! The saturated event in the target, both instances of relative GL₁ and
the degree sandwich. This uses the same object H and the same base b. -/
open IU16410 IU823FO IU881 IU821FO Classical
noncomputable section
namespace IU873
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1600000
set_option maxRecDepth 3800
variable {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M}

open IU873.Machine (jump jumpV jump_mono jump_degree le_jump)

def LowOver (b y : Real M) :=
  TLe b y ∧ degree (jump y) = degree (join y (jump b))

theorem lowD {y : Γ → Real M} (u : RV A x) (v : RV A y) :
    D A fun z => LowOver (x z) (y z) :=
  (D.TLe u v).and ((V.degree (jumpV v)).eq (V.degree (joinV v (jumpV u))))

theorem join_respects {x y : Real M} (h : degree x = degree y) (b : Real M) :
    degree (join x b) = degree (join y b) := by
  obtain ⟨u,v⟩ := (degree_eq _ _).mp h
  exact (degree_eq _ _).mpr ⟨join_le (u.trans (join_l _ _)) (join_r _ _),
    join_le (v.trans (join_l _ _)) (join_r _ _)⟩

theorem low_respects {b x y : Real M} (h : degree x = degree y) (d : LowOver b x) :
    LowOver b y :=
  ⟨d.1.trans ((degree_eq _ _).mp h).1,
   (jump_degree h).symm.trans (d.2.trans (join_respects h _))⟩

theorem low_fair (ad : AD M) (b : Real M) :
    Fair M (fun s => LowOver b (join b s)) := by
  apply fair_mono (IU873.Machine.relative_generalized_low ad b)
  intro s h
  refine ⟨join_l _ _,h.trans ((degree_eq _ _).mpr ?_)⟩
  exact ⟨join_le (join_r _ _) ((join_r b s).trans (join_l _ _)),
    join_le (join_le ((le_jump b).trans (join_l _ _)) (join_r _ _)) (join_l _ _)⟩

def lowSet (b : Real M) :=
  IU881.cut M (degrees M) fun d => ∃ y : Real M, d = degree y ∧ LowOver b y

theorem low_mem (b : Real M) (d : M.obj) :
    M.mem d (lowSet b) ↔ ∃ y : Real M, d = degree y ∧ LowOver b y := by
  have h : D (base M) (fun d => ∃ y : Real M, d = degree y ∧ LowOver b y) := by
    apply D.exR
    let u := RV.view (V.last (base M))
    exact ((V.root M).up.eq (V.degree u)).and (lowD (RV.const _) u)
  unfold lowSet
  rw [mem_cut _ h]
  exact ⟨And.right,fun q => ⟨(mem_degrees _).mpr (let ⟨y,e,_⟩ := q;⟨y,e⟩),q⟩⟩

theorem low_full (ad : AD M) (b : Real M) : M.mem (lowSet b) (translated b) := by
  apply (mem_translated _ _).mpr
  refine ⟨?_,fair_mono (low_fair ad b) (fun _ t => (low_mem _ _).mpr ⟨_,rfl,t⟩)⟩
  intro d v
  obtain ⟨y,rfl,_⟩ := (low_mem _ _).mp v
  exact in_degrees y

theorem output_low (ad : AD M) {I a H : M.obj} {b : Real M} (law : ImageLaw I a H b) :
    Fair M (fun z => ∀ y, degree y = output I a H z → LowOver b y) := by
  have t := low_full ad b
  have e := (law.2 _ ((mem_translated _ _).mp t).1).mpr t
  apply fair_mono ((mem_image _ _ _ _).mp e)
  intro _ r y q
  obtain ⟨x,v,h⟩ := (low_mem _ _).mp r
  exact low_respects (q.trans v).symm h

theorem joint_low (ad : AD M) {S a : M.obj} (l : Listing M S) (u : M.sub S M.omega)
    {b : Real M} (t : Matched S a b) :
    Fair M (fun z => LowOver b (l.joint a b z)) := by
  apply fair_mono ((l.packed_fair u (fun r => LowOver b (join b r))).mpr (low_fair ad b))
  intro z h
  exact low_respects (l.joint_packed u t z).symm h

theorem sandwich {b j y : Real M} (low : LowOver b y) (base : TLe b j)
    (l : TLe j y) (h : TLe y (jump j)) : degree (jump y) = degree (jump j) :=
  (degree_eq _ _).mpr ⟨((degree_eq _ _).mp low.2).1.trans
    (join_le h (jump_mono base)),jump_mono l⟩

end IU873
