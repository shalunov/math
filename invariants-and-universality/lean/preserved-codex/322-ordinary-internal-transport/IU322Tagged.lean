import IU322UnaryTransport
import CECopy

/-! The two tagged columns of an internal joint, at the literal arity two. -/
open IU16410 IU823FO Set Function
open scoped Classical
noncomputable section
namespace IU322.Internal
universe u
variable (M : Model.{u})
set_option maxHeartbeats 1800000

theorem ce_graph (a : M.obj) {p : M.obj → M.obj} (d : V (base M) p) :
    On M (CE321.graph M a p) a p :=
  CE321.mem_img a ((V.root M).ord d)

theorem listed_small (a : M.obj) : CE321.Listed M a ↔ Small M a := by
  rw [← roster_small]
  constructor
  · intro h
    obtain ⟨t,⟨eq,k⟩,r⟩ := CE321.name_exists h
    refine ⟨t,⟨?_,fun i hi => (IU311Internal.letter_iff M _).mpr
      ((k ⟨i,hi⟩).imp (fun s => (M.power_spec _ _).mpr s) id)⟩,fun x => ?_⟩
    · intro z
      exact (congrArg (M.mem z) eq).to_iff.trans (ce_graph M _ (p:=read M t) (by fo) z)
    · rw [r, IU311Internal.Cantor,M.power_spec]
  · intro h
    refine ⟨h.sub,?_⟩
    obtain ⟨p,_,h⟩ := h
    exact ⟨p,fun x => by rw [h,IU311Internal.Cantor,M.power_spec]⟩

theorem ce_large {a : M.obj} (h : CE321.Listed M a) (k : CE321.Endless M a) :
    Large M a := by
  obtain ⟨s,f,_,hf,fi⟩ := (listed_small M a).mp h
  obtain ⟨g,hg,gi⟩ := k
  exact large_from_injections M s hf fi (g:=g) (fun i hi => hg ⟨i,hi⟩)
    fun i j hi hj eq => congrArg N.v (gi ⟨i,hi⟩ ⟨j,hj⟩ eq)

def ix2 : Fin 2 ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
def at2 (i : Fin 2) := num M (ix2 i)
theorem mem_two (w : M.obj) : M.mem w (num M 2) ↔ ∃ i, w = at2 M i := by
  rw [num_iff]
  exact ⟨by rintro ⟨n,h,e⟩; exact ⟨⟨n,h⟩,e⟩,by rintro ⟨i,rfl⟩; exact ⟨_,i.isLt,rfl⟩⟩

theorem at2_inj : Injective (at2 M) := (num_inj M).comp ix2.injective

def table2 (x : Vec M) := (finite_graph M _ _ (mem_two M) (at2_inj M) x).choose

theorem table2_spec (x : Vec M) :
    IU311Internal.On M (num M 2) (table2 M x) ∧ ∀ i, read M (table2 M x) (at2 M i) = x i :=
  (finite_graph M _ _ (mem_two M) (at2_inj M) x).choose_spec

theorem tuple2 {x : Vec M} (h : ∀ i, Small M (x i)) :
    CE321.Tuple M (num M 2) (table2 M x) := by
  constructor
  · exact M.ext _ _ fun z => ((table2_spec M x).1 z).trans
      (ce_graph M _ (p:=read M (table2 M x)) (by fo) z).symm
  · intro i hi
    obtain ⟨j,rfl⟩ := (mem_two M _).mp hi
    rw [(table2_spec M x).2,listed_small]
    exact h _

theorem lift_table (e : M.obj) (x : Vec M) :
    CE321.liftTuple M e (num M 2) (table2 M x) = table2 M (read M e ∘ x) := by
  apply M.ext
  intro z
  rw [CE321.liftTuple,ce_graph M _ (p:=fun i => read M e (read M (table2 M x) i)) (by fo) z,
    (table2_spec M _).1]
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  obtain ⟨j,rfl⟩ := (mem_two M _).mp hi
  dsimp only
  rw [(table2_spec M x).2,(table2_spec M _).2]
  rfl

def sideCode (f : Fin 2 → J) (S : Set J) := finiteCode M ix2 (f ⁻¹' S)
def pack (S : Set J) := M.ordered (sideCode M Sum.inl S) (sideCode M Sum.inr S)
theorem pack_inj : Injective (pack M) := by
  intro S T h
  obtain ⟨l,r⟩ := (ord_iff M _ _ _ _).mp h
  ext (i|i)
  · exact Set.ext_iff.mp (code_inj M ix2 l) i
  · exact Set.ext_iff.mp (code_inj M ix2 r) i

theorem side_mem (f : Fin 2 → J) (S : Set J) (z : M.obj) :
    M.mem z (sideCode M f S) ↔ ∃ i, f i ∈ S ∧ at2 M i = z :=
  code_mem M _ _ _

theorem side_bot (f : Fin 2 → J) : sideCode M f ∅ = M.empty := by
  apply M.ext
  intro z
  exact iff_of_false (by simp [side_mem]) (M.empty_spec _)
theorem side_top (f : Fin 2 → J) : sideCode M f univ = num M 2 := by
  apply M.ext
  intro z
  simp only [side_mem,mem_univ,true_and,mem_two,eq_comm (a:=z)]

theorem side_cap (f : Fin 2 → J) (S T : Set J) :
    sideCode M f (S ∩ T) = CE321.cap M (sideCode M f S) (sideCode M f T) := by
  apply M.ext
  intro z
  rw [CE321.mem_cap,side_mem,side_mem,side_mem]
  constructor
  · rintro ⟨i,⟨s,t⟩,e⟩
    exact ⟨⟨i,s,e⟩,i,t,e⟩
  · rintro ⟨⟨i,s,rfl⟩,j,t,h⟩
    obtain rfl := at2_inj M h
    exact ⟨_,⟨s,t⟩,rfl⟩

theorem side_column (f : Fin 2 → J) (t : J → M.obj) (r : M.obj) :
    sideCode M f {i | M.mem r (t i)} = CE321.col M (num M 2) (table2 M (t ∘ f)) r := by
  apply M.ext
  intro z
  rw [side_mem,CE321.mem_col,mem_two]
  constructor
  · rintro ⟨i,h,rfl⟩
    exact ⟨⟨i,rfl⟩,by rw [(table2_spec M _).2]; exact h⟩
  · rintro ⟨⟨i,rfl⟩,h⟩
    rw [(table2_spec M _).2] at h
    exact ⟨i,h,rfl⟩

def ceJoint (t : J → M.obj) := CE321.joint M (num M 2) (num M 2)
  (table2 M (t ∘ Sum.inl)) (table2 M (t ∘ Sum.inr))

theorem ce_mem {t : J → M.obj} (ht : ∀ i, Small M (t i)) (z : M.obj) :
    M.mem z (ceJoint M t) ↔ z ∈ pack M '' closed M t := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := finite_set M _ ((Set.toFinite (closed M t)).image (pack M))
    apply (hb z).mp
    apply ((CE321.mem_joint _ _ _ _ _).mp h).2
    have atb (x y) : M.atPair b x y ↔
        ∃ S ∈ closed M t, sideCode M Sum.inl S = x ∧ sideCode M Sum.inr S = y := by
      change M.mem _ _ ↔ _
      simp only [hb,mem_image,pack,ord_iff]
    refine ⟨(atb _ _).mpr ⟨∅,fun _ p _ _ _ => p,side_bot M _,side_bot M _⟩,
      (atb _ _).mpr ⟨univ,fun _ _ p _ _ => p,side_top M _,side_top M _⟩,?_,?_⟩
    · intro x y a c hx ha
      obtain ⟨S,s,rfl,rfl⟩ := (atb _ _).mp hx
      obtain ⟨T,u,rfl,rfl⟩ := (atb _ _).mp ha
      exact (atb _ _).mpr ⟨S ∩ T,fun d p q k r => k _ _ (s d p q k r) (u d p q k r),
        side_cap M _ _ _,side_cap M _ _ _⟩
    · intro r _
      exact (atb _ _).mpr ⟨_,fun _ _ _ _ c => c r,side_column M _ t r,side_column M _ t r⟩
  · rintro ⟨S,hS,rfl⟩
    have m := CE321.in_joint (M:=M) (num M 2) (num M 2)
      (table2 M (t ∘ Sum.inl)) (table2 M (t ∘ Sum.inr))
    apply hS {S | M.mem (pack M S) (ceJoint M t)}
    · change M.mem (pack M _) _
      rw [pack,side_bot,side_bot]
      exact m.1
    · change M.mem (pack M _) _
      rw [pack,side_top,side_top]
      exact m.2.1
    · intro S T s u
      change M.mem (pack M _) _
      rw [pack,side_cap,side_cap]
      exact m.2.2.1 _ _ _ _ s u
    · intro r
      change M.mem (pack M _) _
      by_cases hr : M.sub r M.omega
      · rw [pack,side_column,side_column]
        exact m.2.2.2 _ hr
      · have h : {i | M.mem r (t i)} = ∅ := eq_empty_of_forall_notMem
          fun i hi => hr ((M.power_spec _ _).mp ((ht i).1 _ hi))
        rw [h,pack,side_bot,side_bot]
        exact m.1

theorem ce_eq {s t : J → M.obj} (hs : ∀ i, Small M (s i)) (ht : ∀ i, Small M (t i)) :
    ceJoint M s = ceJoint M t ↔ closed M s = closed M t := by
  constructor
  · intro h
    ext S
    have k := (ce_mem M hs (pack M S)).symm.trans
      ((congrArg (M.mem (pack M S)) h).to_iff.trans (ce_mem M ht (pack M S)))
    simpa only [mem_image,(pack_inj M).eq_iff,exists_eq_right] using k
  · intro h
    exact M.ext _ _ fun z => by rw [ce_mem M hs,ce_mem M ht,h]

end IU322.Internal
