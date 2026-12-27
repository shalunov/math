import IU8101KuratowskiUlam

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000


variable {X Dm C R I J K U E x y : M.obj}

/-- Internal category ideal on the original Part address space.
small_cover identifies this with an internal sequence of closed
nowhere dense sets in the piChart topology. -/
abbrev Meager (M : Model.{u}) (X Dm C I : M.obj) (P : M.obj → Prop) :=
  (ProductSpace.mk X Dm C I).Small P

theorem full_split (p : Codes M X Dm C R) (a : Split M I J) :
    (ProductSpace.mk X Dm C M.omega).Divides I J :=
  ⟨⟨fun _ h => h,R,p⟩,a.1,a.2⟩

theorem full_merge (M : Model.{u}) (X Dm C I x y : M.obj) :
    (ProductSpace.mk X Dm C M.omega).merge I x y = patch M I y x := by
  apply On.ext (rest_spec _ _ _).1 (patch_spec _ _ _ _).1
  exact (rest_spec _ _ _).2

/-- Literal sections of the old chart, all parameters at once. -/
theorem sectionAt_ku (ad : AD M) (p : Codes M X Dm C R) (a : Split M I J)
    (b : (piChart M X Dm M.omega).Borel ((piChart M X Dm M.omega).test U)) :
    ∃ F W, On M (Part M X I) F ∧ M.sub W (Part M X I) ∧
      (piChart M X Dm I).Borel ((piChart M X Dm I).test W) ∧
      (∀ x, M.mem x (Part M X I) →
        read M F x = sectionAt M X I J U x ∧
        (piChart M X Dm J).Borel ((piChart M X Dm J).test (read M F x)) ∧
        (M.mem x W ↔ ¬ Meager M X Dm C J (fun y => M.mem y (read M F x)))) ∧
      (¬ Meager M X Dm C M.omega (fun z => M.mem z U) ↔
        ¬ Meager M X Dm C I (fun x => M.mem x W)) := by
  obtain ⟨F,g,l⟩ := section_table p a b
  obtain ⟨W,u,v,t,k⟩ := (full_split p a).kuratowski_ulam ad b
  refine ⟨F,W,g,u,v,fun x hx => ?_,k⟩
  have w := (l x hx).2
  refine ⟨M.ext _ _ (fun y => (w y).trans (section_spec M X I J U x y).symm),
    (l x hx).1,(t x hx).trans (not_congr (ProductSpace.Small.congr ?_))⟩
  intro y hy
  change M.mem y (Part M X J) at hy
  rw [full_merge,w,and_iff_right hy]

theorem prefix_ku (ad : AD M) (p : Codes M X Dm C R) (n : N M)
    (b : (piChart M X Dm M.omega).Borel ((piChart M X Dm M.omega).test U)) :
    let I := initial M n.v
    ∃ W, M.sub W (Part M X I) ∧ (product M X Dm I).Borel ((product M X Dm I).test W) ∧
      (∀ x, M.mem x (Part M X I) → (M.mem x W ↔
        ¬ Meager M X Dm C (tail n) (fun y => M.mem y (sectionAt M X I (tail n) U x)))) ∧
      (¬ Meager M X Dm C M.omega (fun z => M.mem z U) ↔
        ¬ Meager M X Dm C I (fun x => M.mem x W)) := by
  obtain ⟨F,W,_,u,v,t,k⟩ := sectionAt_ku ad p (split_tail n) b
  have r : M.sub (initial M n.v) (initial M n.v) := fun _ h => h
  refine ⟨W,u,(bounded_chart p r _).mpr v,fun x hx => ?_,k⟩
  rw [← (t x hx).1]
  exact (t x hx).2.2

theorem block_ku (ad : AD M) (p : Codes M X Dm C R) {n : N M}
    (k : M.sub K (initial M n.v)) (a : M.sub I K)
    (j : ∀ i, M.mem i J ↔ M.mem i K ∧ ¬ M.mem i I)
    (b : (product M X Dm K).Borel ((product M X Dm K).test U)) :
    ∃ W, M.sub W (Part M X I) ∧ (product M X Dm I).Borel ((product M X Dm I).test W) ∧
      (∀ x, M.mem x (Part M X I) → (M.mem x W ↔
        ¬ Meager M X Dm C J (fun y => M.mem (rest M K (patch M I y x)) U))) ∧
      (¬ Meager M X Dm C K (fun z => M.mem z U) ↔
        ¬ Meager M X Dm C I (fun x => M.mem x W)) := by
  have s : (ProductSpace.mk X Dm C K).Divides I J :=
    ⟨⟨fun i h => prefix_sub n i (k i h),R,p⟩,a,j⟩
  obtain ⟨W,u,v,t,e⟩ := s.kuratowski_ulam ad ((bounded_chart p k _).mp b)
  exact ⟨W,u,(bounded_chart p (n:=n) (I:=I) (fun i h => k _ (a i h)) _).mpr v,t,e⟩

end IU8101.FO
