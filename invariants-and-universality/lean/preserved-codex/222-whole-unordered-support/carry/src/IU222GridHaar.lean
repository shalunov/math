import IU222CarryInverse
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P : Real M → Prop} {g : Real M → Real M} {j b d p q : N M}

def AtLevel (g : Real M → Real M) (m : N M) :=
  ∀ r s, Agree (g r) (g s) m ↔ Agree r s m

def CofinalLevels (g : Real M → Real M) :=
  ∀ k, ∃ m, k ≤ m ∧ AtLevel g m

theorem atLevel_le (f : SignalD M g) (a : AtLevel g j) (h : Region M P) :
    size (fun r => P (g r)) j ≤ size P j := by
  have y : Region M (fun r => P (g r)) := fun r => h (f r)
  apply (size_card y j).le (size_card h j) (f:=fun w => Cyl (g (unword w)) j)
    (graph_exists (cylD (f (unwordD (Num.norm (V.root _)))) (Num.const _)))
  · rintro _ ⟨x,rfl,hx⟩
    exact ⟨_,cyl_eq ((a _ _).mpr (rev (agreeCyl (unword_cyl _)))),hx⟩
  · intro w v l t e
    exact lev_agree (hitLevel l) (hitLevel t) ((a _ _).mp (cyl_agree e))

theorem atLevel_size (f : SignalD M g) (a : AtLevel g j) (h : Region M P)
    {u : Real M → Real M} (v : SignalD M u) (l : AtLevel u j)
    (t : ∀ r, g (u r) = r) : size (fun r => P (g r)) j = size P j := by
  have y := atLevel_le v l (P:=fun r => P (g r)) (fun r => h (f r))
  simp only [t] at y
  exact anti (atLevel_le f a h) y

theorem cofinal_overt (a : CofinalLevels g) (v : Overt P) : Overt (fun r => P (g r)) := by
  intro r hr
  obtain ⟨k,u⟩ := v _ hr
  obtain ⟨m,l,t⟩ := a k
  exact ⟨m,fun s e => u _ (((t r s).mpr e).mono l)⟩

theorem cofinal_charge (a : CofinalLevels g) (f : SignalD M g)
    {U V : Real M} (e : Bound U j)
    (h : ∀ m r, stage V j m r → stage U j m (g r)) : Bound V j := by
  apply (bound_iff _ _).mpr
  intro m
  obtain ⟨n,l,t⟩ := a m
  obtain ⟨k,rfl⟩ := IU821FO.apart l
  have v := size_mono (stageR V j m) (stageR V j (plus m k)) (plus m k)
    (fun r => stage_mono l r)
  rw [size_scale (stageR _ _ _) (stageL _ _ _)] at v
  have u := ll (size_mono (stageR V j (plus m k))
    (P:=stage V j (plus m k)) (Q:=fun r => stage U j (plus m k) (g r))
    (fun r => stageR _ _ _ (f r)) _ (h _)) (atLevel_le f t (stageR _ _ _))
  have z := ll (stretch_mono j (ll v u)) ((bound_iff _ _).mp e _)
  apply cancel_stretch (n:=k)
  rw [stretch_swap]
  change stretch (stretch (charge V j m) k) j ≤ stretch (stretch 1 m) k
  rw [← stretch_assoc 1]
  exact z

/-- Each individual paid row pulls back without a loss in its budget.
Counts may be compared on a cofinal subsequence of entire digits. -/
theorem cofinal_pull (a : CofinalLevels g) (f : SignalD M g)
    {U : Real M} (e : Bound U j) :
    ∃ V : Real M, Bound V j ∧ ∀ x, OpenAt V j x ↔ OpenAt U j (g x) := by
  let Q (_ : N M) (w : N M) := ∀ x, InCyl x w → stage U j (lo w) (g x)
  let x := RV.view (V.last (base M))
  let w := (Num.norm (V.root M)).hi
  obtain ⟨V,v⟩ := mark_set Q (allR ((inCylD x w.up).imp
    (stageD (RV.const _) (Num.const _) w.up.lo (f x))))
  refine ⟨V,cofinal_charge a f e ?_,fun r => ⟨?_,?_⟩⟩
  · rintro m r ⟨t,l,z,y⟩
    exact stage_mono l _ ((v _ _).mp z r y)
  · rintro ⟨t,z,y⟩
    exact stage_open _ ((v _ _).mp z r y)
  · intro u
    obtain ⟨k,c⟩ := (covered _ _ _).mp u
    obtain ⟨n,l,t⟩ := a k
    refine ⟨Cyl r n,(v _ _).mpr ?_,own _ _⟩
    intro s b
    rw [Cyl,lo_tab]
    exact stageL _ _ _ _ _ ((t _ _).mpr (agreeCyl b)) (stage_mono l _ c)

theorem cofinal_thin (a : CofinalLevels g) (f : SignalD M g) (v : Thin P j) :
    Thin (fun r => P (g r)) j := by
  obtain ⟨U,h,w⟩ := v
  obtain ⟨V,l,t⟩ := cofinal_pull a f h
  exact ⟨V,l,fun r v => (t r).mpr (w _ v)⟩

theorem shear_cofinal (h : p < d) (l : q < d) (b e : N M) :
    CofinalLevels (shear b d p q e) :=
  fun k => ⟨_,base_cover (llt (zle p) h) b k,shear_agree h l b e k⟩

theorem shear_signal (b d p q e : N M) : SignalD M (shear b d p q e) :=
  fun r => shearD (Num.const _) (Num.const _) (Num.const _) (Num.const _) (Num.const _) r

theorem shear_size (h : p < d) (l : q < d) (b e j : N M) (t : Region M P) :
    size (fun r => P (shear b d p q e r)) (baseAt b d j) = size P (baseAt b d j) := by
  have v : shear b d p q (bx (bx e 1) 1) = shear b d p q e := by
    funext r
    have a := shear_reverse h l b (bx e 1) (shear b d p q e r)
    rwa [shear_reverse h l b e] at a
  exact atLevel_size (shear_signal _ _ _ _ _) (shear_agree h l b e j) t
    (shear_signal _ _ _ _ (bx e 1)) (shear_agree h l b _ j)
    (fun r => by have z := shear_reverse h l b (bx e 1) r; rwa [v] at z)

end IU222FO.Decode
