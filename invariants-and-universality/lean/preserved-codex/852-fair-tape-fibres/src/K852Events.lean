import K852Cuts
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU852FO
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y : Γ → Real M} {i j : Γ → N M}
open IU851 (mem_meet mem_cup mem_compl)

variable {P Q : Real M → Prop} {F : N M → Real M → Prop}

def event (P : Real M → Prop) := IU851.Cut M (IU851.C M) (fun z => P (view M z))

theorem mem_event (d : Region M P) (z : M.obj) :
    M.mem z (event P) ↔ M.mem z (IU851.C M) ∧ P (view M z) :=
  IU851.cut_spec _ (d (RV.view (V.root M))) _

theorem mem_real (d : Region M P) (a : Real M) : M.mem a.v (event P) ↔ P a := by
  rw [mem_event d,view_eq,IU851.C,and_iff_right ((M.power_spec _ _).mpr a.sub)]

theorem eventD (d : ChoiceDef M F) (v : Num A i) : V A (fun a => event (F (i a))) := by
  apply V.spec (r:=fun a E => ∀ z, M.mem z E ↔ M.mem z (IU851.C M) ∧ F (i a) (view M z))
  · apply D.all
    let z := V.last A.up
    exact (z.mem (V.last A).up).iff ((z.mem (V.const _)).and (d v.up.up (RV.view z)))
  · intro a E
    have m := mem_event (P:=F (i a)) (fun t => d (Num.const _) t)
    exact ⟨fun h => M.ext _ _ fun z => (h z).trans (m z).symm,by rintro rfl; exact m⟩

theorem event_seq (d : ChoiceDef M F) :
    ∃ s, IU851.GraphOn M M.omega s ∧ ∀ n : N M, read M s n.v = event (F n) := by
  let T := fun z => event (F (asN M z))
  obtain ⟨s,e⟩ := replace M.omega ((V.root M).ord (eventD d (Num.norm (V.root M))))
  have r (z) (hz : M.mem z M.omega) : read M s z = T z :=
    IU851.graph_read (P:=fun z => M.mem z M.omega) (g:=T) e hz rfl
  refine ⟨s,fun z => (e z).trans ?_,fun n => ?_⟩
  · exact exists_congr fun z => and_congr_right fun hz => by rw [r z hz]
  · rw [r _ n.ok]; unfold T; rw [asN_v]

theorem region_ex (d : ChoiceDef M F) : Region M (fun a => ∃ i, F i a) := by
  intro Γ A x v; apply D.exN; exact d (Num.norm (V.last _)) v.up

theorem unites {s : M.obj} (d : ChoiceDef M F)
    (r : ∀ n : N M, read M s n.v = event (F n)) (u : Region M P)
    (e : ∀ a, P a ↔ ∃ i, F i a) : IU851.Unites M s (event P) := by
  intro z
  rw [mem_event u,e]
  constructor
  · rintro ⟨m,i,h⟩
    exact ⟨i,by rw [r]; exact (mem_event (fun t => d (Num.const _) t) _).mpr ⟨m,h⟩⟩
  · rintro ⟨i,h⟩
    rw [r] at h
    obtain ⟨m,b⟩ := (mem_event (P:=F i) (fun t => d (Num.const _) t) _).mp h
    exact ⟨m,i,b⟩

theorem measurable_union (d : ChoiceDef M F) (p : ∀ i, IU851.Borel M (event (F i)))
    (u : Region M P) (e : ∀ a, P a ↔ ∃ i, F i a) : IU851.Borel M (event P) := by
  refine ⟨fun z m => ((mem_event u z).mp m).1,fun D h => ?_⟩
  obtain ⟨s,t,r⟩ := event_seq d
  exact h.union s _ ⟨t,fun i => by rw [r]; exact (p i).2 D h⟩ (unites d r u e)

theorem measurable_neg (d : Region M P) (p : IU851.Borel M (event P)) :
    IU851.Borel M (event (fun a => ¬P a)) := by
  have e : event (fun a => ¬P a) = IU851.compl M (IU851.C M) (event P) := by
    apply M.ext; intro z
    rw [mem_event (P:=fun a => ¬P a) (fun v => (d v).neg),mem_compl,mem_event d]
    exact and_congr_right fun h => by rw [and_iff_right h]
  rw [e]; exact IU851.borel_complement p

def atom (n w : N M) (a : Real M) := Cyl a n = w
theorem atomD (t : Num A i) (u : Num A j) (v : RV A x) :
    D A (fun a => atom (i a) (j a) (x a)) := (cylD v t).eq u
theorem atomR (n w : N M) : Region M (atom n w) :=
  fun v => atomD (Num.const _) (Num.const _) v
theorem cylinder (a : Real M) (n : N M) :
    ∃ s, M.sub s n.v ∧ IU851.Cylinder M n s (event (atom n (Cyl a n))) := by
  refine ⟨IU851.meet M n.v a.v,fun z u => ((mem_meet _ _ _).mp u).1,fun z => ?_⟩
  rw [mem_event (atomR _ _)]
  apply and_congr_right
  intro hz
  let b : Real M := ⟨z,(M.power_spec _ _).mp hz⟩
  change atom n (Cyl a n) (view M b.v) ↔ _
  rw [view_eq]
  constructor
  · intro w i hi
    have c : InCyl b (Cyl a n) := by rw [←show Cyl b n = Cyl a n from w]; exact own _ _
    rw [mem_meet,and_iff_right (show M.mem i.v n.v from hi)]
    change M.mem i.v b.v ↔ _
    rw [←bit_one,←bit_one,agreeCyl c i hi]
  · intro w
    apply cyl_eq
    intro i hi
    have l := w i hi
    rw [mem_meet,and_iff_right (show M.mem i.v n.v from hi)] at l
    unfold bit
    change M.mem i.v b.v ↔ _ at l
    simp only [l]

theorem atom_measurable {n w : N M} (v : Level n w) : IU851.Borel M (event (atom n w)) := by
  obtain ⟨a,rfl⟩ := v
  obtain ⟨s,u,c⟩ := cylinder a n
  exact ⟨fun _ h => ((c _).mp h).1,fun _ h => h.basic n s _ u c⟩

theorem local_measurable {n : N M} (d : Region M P) (l : Local n P) :
    IU851.Borel M (event P) := by
  let H := fun w a => slice P n w ∧ atom n w a
  have h : ChoiceDef M H := fun i v =>
    (sliceD d (Num.const _) i).and (atomD (Num.const _) i v)
  apply measurable_union h _ d
  · exact fun a => ⟨fun t => ⟨_,⟨a,rfl,t⟩,rfl⟩,fun ⟨_,s,r⟩ =>
      from_slice l ((show _ = Cyl a n from Eq.symm r) ▸ s)⟩
  intro w
  by_cases u : slice P n w
  · have e : H w = atom n w := funext fun _ => propext (and_iff_right u)
    rw [e]; obtain ⟨a,rfl,_⟩ := u; exact atom_measurable ⟨a,rfl⟩
  have e : event (H w) = M.empty := by
    apply M.ext; intro z
    rw [mem_event (P:=H w) (fun v => h (Num.const _) v)]
    exact iff_of_false (fun p => u p.2.1) (M.empty_spec _)
  rw [e]; exact IU851.borel_empty M
end IU852FO
