import S852Intersections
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

variable {s U : M.obj}
def accum (M : Model.{u}) (s : M.obj) (n : N M) :=
  IU851.Cut M (C M) (fun z => ∃ i : N M, i < n ∧ M.mem z (read M s i.v))
theorem mem_accum (s : M.obj) (n : N M) (z : M.obj) :
    M.mem z (accum M s n) ↔ M.mem z (C M) ∧ ∃ i : N M, i < n ∧ M.mem z (read M s i.v) :=
  IU851.cut_spec _ (by apply D.exN; fd) _
theorem accumV (s : M.obj) (u : Num A i) : V A (fun t => accum M s (i t)) := by
  apply V.spec (r:=fun t B => ∀ z, M.mem z B ↔ M.mem z (C M) ∧
    ∃ k : N M, k < i t ∧ M.mem z (read M s k.v))
  · fd
  intro t B
  exact ⟨fun h => M.ext _ _ fun z => (h z).trans (mem_accum _ _ _).symm,
    by rintro rfl; exact mem_accum _ _⟩

theorem gen_accum (t : IU851.Seq M (Gen M) s) (n : N M) :
    Gen M (accum M s n) := by
  apply D.ind (r:=fun j => Gen M (accum M s j)) (genD (accumV s (Num.norm (V.root _)))) _ _ n
  · have e : accum M s 0 = M.empty := by
      apply M.ext; intro z; rw [mem_accum]
      exact iff_of_false (fun ⟨_,i,l,_⟩ => lt0 _ l) (M.empty_spec _)
    rw [e]; exact gen_empty _
  intro i h
  have e : accum M s (S i) = IU851.cup M (accum M s i) (read M s i.v) := by
    apply M.ext; intro z; rw [mem_accum,mem_cup,mem_accum]
    constructor
    · rintro ⟨m,j,l,v⟩
      rcases ltS.mp l with rfl|g
      · exact .inr v
      exact .inl ⟨m,j,g,v⟩
    · rintro (⟨m,j,l,v⟩|v)
      · exact ⟨m,j,trans l (next _),v⟩
      exact ⟨(t.2 i).1 z v,i,next _,v⟩
  rw [e]; exact gen_union h (t.2 i)

theorem gen_countable (t : IU851.Seq M (Gen M) s) (u : IU851.Unites M s U) :
    Gen M U := by
  obtain ⟨g,v,e⟩ := sequence (F:=accum M s) (accumV s (Num.norm (V.root _)))
  apply (gen_system M).2.2.2 g U ⟨v,fun i => by rw [e]; exact gen_accum t i⟩
  · intro i j l z; rw [e,e,mem_accum,mem_accum]
    exact fun ⟨a,k,b,h⟩ => ⟨a,k,tll b l,h⟩
  intro z; rw [u]
  constructor
  · rintro ⟨j,h⟩
    exact ⟨S j,by rw [e,mem_accum]; exact ⟨(t.2 j).1 _ h,j,next _,h⟩⟩
  rintro ⟨j,h⟩; rw [e,mem_accum] at h
  obtain ⟨_,k,_,v⟩ := h; exact ⟨k,v⟩

theorem gen_cylinder (w : IU851.Cylinder M n s U) : Gen M U := by
  by_cases h : ∃ z, M.mem z U
  · obtain ⟨z,h⟩ := h
    obtain ⟨u,v⟩ := (w z).mp h
    let a : Real M := ⟨z,(M.power_spec _ _).mp u⟩
    have e : U = event (atom n (Cyl a n)) := by
      apply M.ext; intro y
      rw [w,mem_event (atomR _ _)]
      apply and_congr_right; intro t
      let b : Real M := ⟨y,(M.power_spec _ _).mp t⟩
      change _ ↔ atom n (Cyl a n) (view M b.v)
      rw [view_eq]
      constructor
      · intro p; apply cyl_eq
        intro i l
        have r : M.mem i.v b.v ↔ M.mem i.v a.v := (p i l).trans (v i l).symm
        unfold bit; simp only [r]
      · intro p i l
        have q : Agree a b n := agreeCyl (by rw [←show Cyl b n = Cyl a n from p]; exact own _ _)
        apply Iff.trans _ (v i l)
        change M.mem i.v b.v ↔ M.mem i.v a.v
        rw [←bit_one,←bit_one,q _ l]
    rw [e]; exact (gen_system M).2.1 _ _
  have e : U = M.empty := M.ext _ _ fun z =>
    iff_of_false (fun t => h ⟨z,t⟩) (M.empty_spec _)
  rw [e]; exact gen_empty _

theorem gen_borel (h : IU851.Borel M U) : Gen M U := by
  obtain ⟨E,e⟩ := sep (M.power (C M)) (genD (V.root M))
  have r : holdsSet M E = Gen M := funext fun z => propext
    ((e z).trans ⟨And.right,fun p => ⟨(M.power_spec _ _).mpr p.1,p⟩⟩)
  have t : IU851.CylSigma M E := by
    refine ⟨fun z m => ((e z).mp m).1,fun n s B _ c => ?_,fun B b => ?_,fun s B w v => ?_⟩
    · change holdsSet M E B; rw [r]; exact gen_cylinder c
    · change holdsSet M E B at b
      change holdsSet M E _
      rw [r] at b ⊢; exact gen_neg b
    · change IU851.Seq M (holdsSet M E) s at w
      change holdsSet M E _
      rw [r] at w ⊢; exact gen_countable w v
  exact ((e _).mp (h.2 E t)).2
end IU852FO.Sampler
