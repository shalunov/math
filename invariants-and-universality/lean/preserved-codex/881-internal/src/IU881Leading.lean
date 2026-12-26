import IU881Binary
import IU823Scope
/-!
A direct application of the internal eventual-ideal theorem to an arbitrary
Martin-valued output of the product. Its ideal at x consists of precisely
the degrees below almost every output in the x-section.
-/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i : Γ → N M}


def below (M : Model.{u}) (d e : M.obj) :=
  ∃ x y : Real M, d = degree x ∧ e = degree y ∧ TLe x y

theorem belowD (u : V A f) (v : V A g) : D A (fun x => below M (f x) (g x)) := by
  unfold below; sets881

theorem below_deg (r s : Real M) : below M (degree r) (degree s) ↔ TLe r s := by
  constructor
  · rintro ⟨x,y,e,k,h⟩
    exact ((degree_eq _ _).mp e).1.trans (h.trans ((degree_eq _ _).mp k).2)
  · exact fun h => ⟨r,s,rfl,rfl,h⟩

theorem below_refl {x : M.obj} (hx : M.mem x (degrees M)) : below M x x := by
  obtain ⟨r,rfl⟩ := (mem_degrees _).mp hx
  exact (below_deg _ _).mpr (TLe.refl _)

theorem below_trans {x y z : M.obj} (p : below M x y) (q : below M y z) :
    below M x z := by
  obtain ⟨a,b,rfl,rfl,h⟩ := p
  obtain ⟨c,d,e,rfl,k⟩ := q
  exact (below_deg _ _).mpr (h.trans (((degree_eq _ _).mp e).1.trans k))

theorem below_join {x y : Real M} {z : M.obj}
    (p : below M (degree x) z) (q : below M (degree y) z) :
    below M (degree (join x y)) z := by
  obtain ⟨_,b,_,rfl,_⟩ := show below M (degree x) z from p
  exact (below_deg _ _).mpr (join_le ((below_deg _ _).mp p) ((below_deg _ _).mp q))

def coneAt (M : Model.{u}) (d : M.obj) :=
  cut M (degrees M) fun t => below M d t

theorem mem_coneAt (d t : M.obj) :
    M.mem t (coneAt M d) ↔ M.mem t (degrees M) ∧ below M d t :=
  mem_cut _ (belowD (V.const _) (V.root M)) _

theorem coneAt_full (r : Real M) : M.mem (coneAt M (degree r)) (martin M) := by
  apply (mem_martin _).mpr
  exact ⟨fun _ h => ((mem_coneAt _ _).mp h).1,r,fun x hx =>
    (mem_coneAt _ _).mpr ⟨in_degrees _,(below_deg _ _).mpr hx⟩⟩

def output (M : Model.{u}) (I a f d : M.obj) (z : Real M) :=
  read M f (M.ordered d (vector M I a z))

abbrev source (M : Model.{u}) (I : M.obj) := cross M (degrees M) (vectors M I)

def dominates (M : Model.{u}) (I a f : M.obj) :=
  cones M fun d => Fair M fun z => below M d (output M I a f d z)

def lowerIdeal (M : Model.{u}) (I a f d : M.obj) :=
  cut M (degrees M) fun t => Fair M fun z => below M t (output M I a f d z)

theorem lowerD (I a f : M.obj) (u : V A g) (v : V A h) :
    D A (fun x => Fair M fun z => below M (h x) (output M I a f (g x) z)) := by
  apply fairD
  intro Δ B l t e k
  exact belowD (v.pull e) ((V.const _).rd ((u.pull e).ord (vectorV _ _ k)))

theorem lowerV (I a f : M.obj) (u : V A g) :
    V A (fun x => lowerIdeal M I a f (g x)) :=
  vcut (V.const _) (lowerD _ _ _ u.up (V.last _))

theorem lower_mem (I a f d t : M.obj) :
    M.mem t (lowerIdeal M I a f d) ↔ M.mem t (degrees M) ∧
      Fair M (fun z => below M t (output M I a f d z)) :=
  mem_cut _ (lowerD _ _ _ (V.const _) (V.root M)) _

theorem lower_field (I a f : M.obj) :
    Field (fun x : Real M => lowerIdeal M I a f (degree x)) := by
  obtain ⟨s,e⟩ := IU823FO.replace (M.power M.omega)
    ((V.root M).ord (lowerV I a f (V.degree (RV.view (V.root M)))))
  refine ⟨s,fun z => (e z).trans ?_⟩
  constructor
  · rintro ⟨x,hx,rfl⟩
    let r : Real M := ⟨x,(M.power_spec _ _).mp hx⟩
    exact ⟨r,congrArg (fun y => M.ordered x (lowerIdeal M I a f (degree y))) (view_eq r)⟩
  · rintro ⟨x,rfl⟩; exact ⟨_,(M.power_spec _ _).mpr x.sub,by rw [view_eq]⟩

def zeroTape (M : Model.{u}) : Real M := ⟨M.empty,fun _ h => (M.empty_spec _ h).elim⟩
theorem zero_le (x : Real M) : TLe (zeroTape M) x := by
  apply (Computes.kon (o:=bit x) 0).cong
  intro i; simp only [bit,zeroTape,M.empty_spec,ite_false]

theorem leading_dominates (ad : AD M) {I a f : M.obj}
    (hf : Maps M (source M I) (degrees M) f)
    (law : ∀ B, M.sub B (degrees M) →
      (M.mem B (martin M) ↔ M.mem (pull M (source M I) f B) (outer M I a))) :
    dominates M I a f := by
  have k := lower_field I a f
  have sub (x : Real M) (t) (h : M.mem t (lowerIdeal M I a f (degree x))) :=
    (mem_degrees _).mp (((lower_mem _ _ _ _ _).mp h).1)
  have ne (x : Real M) : ∃ r : Real M, M.mem (degree r) (lowerIdeal M I a f (degree x)) := by
    refine ⟨zeroTape M,(lower_mem _ _ _ _ _).mpr ⟨in_degrees _,(fair_true M).mono ?_⟩⟩
    intro z _
    obtain ⟨y,e⟩ := (mem_degrees _).mp
      (hf.2 _ (in_cross (in_degrees x) (vector_in I a z)))
    unfold output; rw [e]; exact (below_deg _ _).mpr (zero_le _)
  have down (x r s : Real M) (e : TLe r s)
      (p : M.mem (degree s) (lowerIdeal M I a f (degree x))) :
      M.mem (degree r) (lowerIdeal M I a f (degree x)) :=
    (lower_mem _ _ _ _ _).mpr ⟨in_degrees _,((lower_mem _ _ _ _ _).mp p).2.mono
      (fun _ h => below_trans ((below_deg _ _).mpr e) h)⟩
  have joins (x r s : Real M)
      (p : M.mem (degree r) (lowerIdeal M I a f (degree x)))
      (q : M.mem (degree s) (lowerIdeal M I a f (degree x))) :
      M.mem (degree (join r s)) (lowerIdeal M I a f (degree x)) :=
    (lower_mem _ _ _ _ _).mpr ⟨in_degrees _,(((lower_mem _ _ _ _ _).mp p).2.inter
      ((lower_mem _ _ _ _ _).mp q).2).mono (fun _ h => below_join h.1 h.2)⟩
  have eventual (r : Real M) : ∃ b : Real M, ∀ x, TLe b x →
      M.mem (degree r) (lowerIdeal M I a f (degree x)) := by
    have h := coneAt_full r
    have t := (law _ ((mem_martin _).mp h).1).mp h
    obtain ⟨b,hb⟩ := ((mem_outer _ _ _).mp t).2
    refine ⟨b,fun x hx => (lower_mem _ _ _ _ _).mpr ⟨in_degrees _,(hb x hx).mono ?_⟩⟩
    exact fun _ hu => ((mem_coneAt _ _).mp ((mem_pull _ _ _ _).mp hu).2).2
  obtain ⟨c,hc⟩ := printed_eventual_membership_8_2_3 M ad _ k sub ne down joins eventual
  exact ⟨c,fun x hx => ((lower_mem _ _ _ _ _).mp (hc x hx)).2⟩
end IU881
