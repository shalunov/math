import RelayFiniteSupportResampleNative

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest

namespace IU13B2.Dyadic.InternalTree.Loom

def Separates (V : ZFCModel.{0}) (a u v : V.obj) :=
  (V.mem a u ∧ ¬ V.mem a v) ∨ (V.mem a v ∧ ¬ V.mem a u)

private def SeparatingValues (V : ZFCModel.{0}) (X f g h : V.obj) :=
  ∀ x, V.mem x X → ∀ y, V.mem y X → ∀ z, V.mem z X → ∀ w, V.mem w X →
    graphIn V X f x y → graphIn V X g x z → graphIn V X h x w →
    y ≠ z → Separates V w y z

private theorem separatingValues_adm (V : ZFCModel.{0}) :
    Adm V (fun X q => SeparatingValues V X (q 0) (q 1) (q 2)) := by
  have f := graphIn_adm V 0 3 4 (by decide) (by decide) (by decide)
  have g := graphIn_adm V 1 3 5 (by decide) (by decide) (by decide)
  have h := graphIn_adm V 2 3 6 (by decide) (by decide) (by decide)
  have a := Emb.member V 6 4
  have b := Emb.member V 6 5
  have d := ((a.and b.neg).or (b.and a.neg))
  refine (f.imp (g.imp (h.imp ((Emb.equal V 4 5).neg.imp d))) |>.all 6 |>.all 5 |>.all 4 |>.all 3).congr ?_
  intro X q
  simp (disch := decide) only [SeparatingValues,Separates,Function.update_self,Function.update_of_ne]

/-- The elementary factor image is extensional on a common seed:
a difference between two output sets is witnessed by another
represented value from that same finite seed. -/
theorem separate_seed_values {V : ZFCModel.{0}} {X Y j D A z f g u v a₀ : V.obj}
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (dX : V.mem D X) (aX : V.mem A X) (fx : V.mem f X) (gx : V.mem g X)
    (fm : V.Map f D A) (gm : V.Map g D A) (TA : V.isTrans A) (non : V.mem a₀ A)
    (bound : ∀ h, V.Map h D A → V.mem h X)
    (seed : V.mem z (V.app j D)) (zu : V.atPair (V.app j f) z u)
    (zv : V.atPair (V.app j g) z v) (uv : u ≠ v) :
    ∃ h w, V.mem h X ∧ V.Map h D A ∧ V.mem w (V.app j A) ∧
      V.atPair (V.app j h) z w ∧ Separates V w u v := by
  classical
  obtain ⟨R,r⟩ := V.relate D A (push f (V.env g))
    (fun s => ∀ u v, V.atPair (s 2) (s 0) u → V.atPair (s 3) (s 0) v →
      u ≠ v → Separates V (s 1) u v) (by unfold Separates; sets16410)
  change V.Rel D A R (fun x w => ∀ u v, V.atPair f x u → V.atPair g x v →
    u ≠ v → Separates V w u v) at r
  obtain ⟨h,hm,row⟩ := select r (by
    intro x xd
    have y := fm.2 _ xd
    have z := gm.2 _ xd
    by_cases eq : V.app f x = V.app g x
    · refine ⟨a₀,non,?_⟩
      intro y' z' fy gz ne
      exact (ne ((map_at fm fy).symm.trans (eq.trans (map_at gm gz)))).elim
    · have w : ∃ w, Separates V w (V.app f x) (V.app g x) := by
        apply Classical.byContradiction
        intro bad
        apply eq
        apply V.laws.ext
        intro w
        exact ⟨fun wy => Classical.byContradiction (fun wz => bad ⟨w,.inl ⟨wy,wz⟩⟩),
          fun wz => Classical.byContradiction (fun wy => bad ⟨w,.inr ⟨wz,wy⟩⟩)⟩
      obtain ⟨w,sep⟩ := w
      have wa := sep.elim (fun h => TA _ y.1 _ h.1) (fun h => TA _ z.1 _ h.1)
      exact ⟨w,wa,fun y' z' fy gz _ =>
        (map_at fm fy) ▸ ((map_at gm gz) ▸ sep)⟩)
  have hX := bound _ hm
  have src : SeparatingValues V X f g h := by
    intro x xX y yX z zX w wX fy gz hw ne
    have p := (graphIn_iff tx fx xX yX).mp fy
    have q := (graphIn_iff tx gx xX zX).mp gz
    have t := (graphIn_iff tx hX xX wX).mp hw
    have rr := row _ (pair_domain fm p).1 y z p q ne
    exact map_at hm t ▸ rr
  have zz := ty _ (e.1.2 _ dX).1 _ seed
  obtain ⟨u',ua,_,ue⟩ := seed_image_apply e tx ty dX fx aX fm seed
  obtain ⟨v',va,_,ve⟩ := seed_image_apply e tx ty dX gx aX gm seed
  obtain ⟨w,wa,zw,_⟩ := seed_image_apply e tx ty dX hX aX hm seed
  have eu := ue _ zu
  have ev := ve _ zv
  subst u' v'
  have aY := (e.1.2 _ aX).1
  have img := (e.transfer3 (separatingValues_adm V) fx gx hX).mp src
  exact ⟨h,w,hX,hm,wa,zw,img _ zz _ (ty _ aY _ ua) _ (ty _ aY _ va) _ (ty _ aY _ wa)
    ((graphIn_iff ty (e.1.2 _ fx).1 zz (ty _ aY _ ua)).mpr zu)
    ((graphIn_iff ty (e.1.2 _ gx).1 zz (ty _ aY _ va)).mpr zv)
    ((graphIn_iff ty (e.1.2 _ hX).1 zz (ty _ aY _ wa)).mpr zw) uv⟩

end IU13B2.Dyadic.InternalTree.Loom
