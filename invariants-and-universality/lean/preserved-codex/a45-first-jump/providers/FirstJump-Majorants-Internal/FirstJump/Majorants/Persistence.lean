import FirstJump.Majorants.Trial
/-! Every model-finite family of live rectangles needs only an internal
finite initial segment of the base and positive part of the chart. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Majorants.Internal
universe u
variable {M : Model.{u}}
open Classical RR.Internal Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {X Y : Γ → Real M}
variable {m n x y z w a c h d l r s t p q : N M} {E b U Z α β : Real M} {f g : Fn M}

def Reads (Z U : Real M) (l : N M) :=
  ∀ i, i < l → bit Z i = 1 → bit U i = 1

theorem smaller {j : N M} (d : Reads Z U l) (p : j ≤ l) : Reads Z U j :=
  fun i h => d i (tll h p)

theorem bounded_tests (n : N M) :
    ∃ l, ∀ w, w < n → lo (baseWord w) ≤ l ∧ ∀ i, i < lo (tests w) → look (tests w) i < l := by
  let P := fun (w l : N M) => lo (baseWord w) ≤ l ∧ ∀ i, i < lo (tests w) → look (tests w) i < l
  have q : SeqDef M P := by
    intro Γ A i j a b
    have t := Num.norm (V.last A)
    exact (a.lo.lo.le b).and (D.allN ((t.lt a.hi.lo.lo.up).imp
      ((a.hi.lo.up.look t).lt b.up)))
  have e (w : N M) (_ : w < n) : ∃ l, P w l := by
    have v : Inside (look (tests w)) := graph_exists ((Num.const _).look (Num.norm (V.root _)))
    obtain ⟨d,u⟩ := finite_bound v (lo (tests w))
    exact ⟨plus (lo (baseWord w)) (S d),leP _ _,fun i h => tll (ltS.mpr (u i h)) (leQ _ _)⟩
  obtain ⟨w,v⟩ := finite_witness q n e
  have b : Inside (look w) := graph_exists ((Num.const _).look (Num.norm (V.root _)))
  obtain ⟨l,z⟩ := finite_bound b n
  exact ⟨l,fun i h => ⟨ll (v i h).1 (z i h),fun j t => tll ((v i h).2 j t) (z i h)⟩⟩

theorem persistent (n : N M) :
    ∃ l, ∀ {b' : Real M} {Z U : Real M}, Agree b b' l → Reads Z U l →
      ∀ w, w < n → Live E b Z h w → Live E b' U h w := by
  obtain ⟨l,s⟩ := bounded_tests n
  refine ⟨l,fun a d w r t => ⟨t.1,t.2.1.transfer (a.mono (s w r).1),?_⟩⟩
  intro i y
  exact d _ ((s w r).2 i y) (t.2.2 i y)

theorem mass_mono {b' : Real M} (v : n ≤ l)
    (u : ∀ w, w < n → Live E b Z h w → Live E b' U h w)
    (a : Real M) (p : ev m ≤ n) :
    stretch (mass E b Z h n a m) l ≤ stretch (mass E b' U h l a m) n := by
  have d : size (Part E b Z h n a m) l ≤ size (Part E b' U h l a m) l := by
    apply size_mono (partR _ _ _ _ _ _ _) (partR _ _ _ _ _ _ _)
    rintro _ ⟨s,w,⟨i,j,k⟩,d,y⟩
    exact ⟨s,w,⟨tll i v,ll j v,ll k v⟩,u _ i d,y⟩
  obtain ⟨r,rfl⟩ := apart v
  rw [size_scale (partR _ _ _ _ _ _ _) (partL _ _ _ _ _ p)] at d
  rw [mass,mass,stretch_swap,stretch_assoc,stretch_swap _ n r,stretch_swap _ m n]
  exact stretch_mono _ (stretch_mono _ d)

theorem fiber_mass (E b Z : Real M) (h : N M) (x : Real M) (e : n ≤ m) :
    stretch (size (Fiber E b Z h n x) n) (ev m) ≤
      stretch (mass E b Z h (ev m) x m) n := by
  have u : size (Fiber E b Z h n x) m ≤ size (Part E b Z h (ev m) x m) (ev m) := by
    apply product_lower (fiberR _ _ _ _ _ _) (partR _ _ _ _ _ _ _) x
    intro y a
    refine ⟨?_,trial_mono (ll e (leP _ _)) (fun _ _ p => p) _ a⟩
    rw [strip,pair_join]
    exact fun _ _ => rfl
  obtain ⟨t,rfl⟩ := apart e
  rw [size_scale (fiberR _ _ _ _ _ _) (fiberL _ _ _ _ _ _)] at u
  rw [ev,stretch_assoc,stretch_assoc (size _ _) n t,stretch_swap (size _ _) n t,mass,stretch_swap _ (plus n t) n]
  exact stretch_mono _ (stretch_mono _ u)

end FirstJump.Majorants.Internal
