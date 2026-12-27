import S852Families
open IU16410 IU823FO IU821FO IU852FO Classical
open IU851 (UnitValue Adds BorelProb Fair C mem_cup mem_compl mem_meet mem_pre)
noncomputable section
namespace IU852FO.Sampler
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3900
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y : Γ → Real M} {i j : Γ → N M} {f g : Γ → M.obj}
local infixl:70 " ⊗ " => prod
local infixl:65 " ⊞ " => plus
variable {X Y Z T μ coin : M.obj} {a b c d e n m k : N M}

variable {U V s : M.obj}
theorem zero_atom (a : Real M) : event (atom 0 (Cyl a 0)) = C M := by
  apply M.ext; intro z; rw [mem_event (atomR _ _)]
  exact and_iff_left (cyl_eq (fun i l => (lt0 i l).elim))
theorem gen_top (M : Model.{u}) : Gen M (C M) :=
  zero_atom (view M M.empty) ▸ (gen_system M).2.1 0 (view M M.empty)
theorem gen_neg (u : Gen M U) : Gen M (IU851.compl M (C M) U) :=
  (gen_system M).2.2.1 U _ u (gen_top M) u.1
theorem gen_empty (M : Model.{u}) : Gen M M.empty := by
  have e : IU851.compl M (C M) (C M) = M.empty := by
    apply M.ext; intro z; rw [mem_compl]
    exact iff_of_false (fun p => p.2 p.1) (M.empty_spec _)
  rw [←e]; exact gen_neg (gen_top M)

theorem meet_of_sub (l : M.sub U V) : IU851.meet M U V = U :=
  M.ext _ _ fun z => (mem_meet _ _ _).trans ⟨And.left,fun h => ⟨h,l z h⟩⟩
theorem atom_down (a b : Real M) (l : n ≤ m)
    (h : M.mem X (event (atom n (Cyl a n)))) (t : M.mem X (event (atom m (Cyl b m)))) :
    M.sub (event (atom m (Cyl b m))) (event (atom n (Cyl a n))) := by
  intro z p
  obtain ⟨u,e⟩ := (mem_event (atomR _ _) _).mp p
  have s := ((mem_event (atomR _ _) _).mp h).2
  have r := ((mem_event (atomR _ _) _).mp t).2
  have f : Cyl (view M z) m = Cyl (view M X) m := Eq.trans e (Eq.symm r)
  have d : Agree (view M X) (view M z) m := agreeCyl (by rw [←f]; exact own _ _)
  exact (mem_event (atomR _ _) z).mpr ⟨u,(cyl_eq (d.mono l)).symm.trans s⟩

theorem atom_inter (n m : N M) (a b : Real M) :
    Gen M (IU851.meet M (event (atom n (Cyl a n))) (event (atom m (Cyl b m)))) := by
  let W := IU851.meet M (event (atom n (Cyl a n))) (event (atom m (Cyl b m)))
  by_cases h : ∃ z, M.mem z W
  · obtain ⟨z,v⟩ := h
    obtain ⟨p,q⟩ := (mem_meet _ _ _).mp v
    rcases total n m with l|l
    · rw [meet_comm,meet_of_sub (atom_down a b l p q)]
      exact (gen_system M).2.1 _ _
    rw [meet_of_sub (atom_down b a (le_of_lt l) q p)]
    exact (gen_system M).2.1 _ _
  have e : W = M.empty := M.ext _ _ fun z =>
    iff_of_false (fun v => h ⟨z,v⟩) (M.empty_spec _)
  change Gen M W
  exact e.symm ▸ gen_empty M

/-- The class of events whose intersection with U is generated
is again a system whenever it contains the basic cylinders. -/
def TestMeet (M : Model.{u}) (U V : M.obj) :=
  M.sub V (C M) ∧ Gen M (IU851.meet M U V)

theorem meet_elim (v : Gen M V)
    (b : ∀ n (r : Real M), Gen M (IU851.meet M U (event (atom n (Cyl r n))))) :
    Gen M (IU851.meet M U V) := by
  have d : D (base M) (TestMeet M U) := by
    apply D.and
    · unfold Sets.sub; fd
    exact genD (meetV (IU823FO.V.const _) (IU823FO.V.root _))
  suffices p : System M (TestMeet M U) from (gen_elim d p v).2
  refine ⟨fun _ h => h.1,fun n r => ⟨(gen_system M).2.1 n r |>.1,b _ _⟩,?_,?_⟩
  · intro X Y x y l
    refine ⟨fun z w => y.1 z ((mem_compl _ _ _).mp w).1,?_⟩
    have e : IU851.meet M U (IU851.compl M Y X) =
        IU851.compl M (IU851.meet M U Y) (IU851.meet M U X) := by
      apply M.ext; intro z; rw [mem_meet,mem_compl,mem_compl,mem_meet,mem_meet]
      exact ⟨fun p => ⟨⟨p.1,p.2.1⟩,fun h => p.2.2 h.2⟩,
        fun p => ⟨p.1.1,p.1.2,fun h => p.2 ⟨p.1.1,h⟩⟩⟩
    rw [e]
    apply (gen_system M).2.2.1 _ _ x.2 y.2
    intro z; rw [mem_meet,mem_meet]; exact fun h => ⟨h.1,l _ h.2⟩
  · intro s A t i u
    refine ⟨fun z h => ?_,?_⟩
    · obtain ⟨j,hj⟩ := (u z).mp h; exact (t.2 j).1 z hj
    obtain ⟨g,e,r⟩ := sequence (F:=fun n => IU851.meet M U (read M s n.v))
      (meetV (IU823FO.V.const _) ((IU823FO.V.const _).rd (Num.norm (IU823FO.V.root M)).v))
    apply (gen_system M).2.2.2 g _ ⟨e,fun n => by rw [r]; exact (t.2 n).2⟩
    · intro j k l z; rw [r,r,mem_meet,mem_meet]; exact fun h => ⟨h.1,i j k l z h.2⟩
    · intro z; rw [mem_meet,u]
      constructor
      · rintro ⟨a,n,h⟩; exact ⟨n,by rw [r,mem_meet]; exact ⟨a,h⟩⟩
      rintro ⟨n,h⟩; rw [r,mem_meet] at h; exact ⟨h.1,n,h.2⟩

theorem gen_inter (a : Gen M U) (b : Gen M V) : Gen M (IU851.meet M U V) := by
  apply meet_elim b
  intro n r; rw [meet_comm]
  exact meet_elim a (fun j x => atom_inter n j r x)

theorem gen_union (a : Gen M U) (b : Gen M V) : Gen M (IU851.cup M U V) := by
  have h := gen_neg (gen_inter (gen_neg a) (gen_neg b))
  have e : IU851.cup M U V =
      IU851.compl M (C M) (IU851.meet M (IU851.compl M (C M) U) (IU851.compl M (C M) V)) := by
    apply M.ext; intro z; rw [mem_cup,mem_compl,mem_meet,mem_compl,mem_compl]
    exact ⟨fun t => ⟨t.elim (a.1 z) (b.1 z),fun q => t.elim q.1.2 q.2.2⟩,
      fun t => if p : M.mem z U then .inl p else .inr
        (not_not.mp (fun q => t.2 ⟨⟨t.1,p⟩,t.1,q⟩))⟩
  rwa [e]
end IU852FO.Sampler
