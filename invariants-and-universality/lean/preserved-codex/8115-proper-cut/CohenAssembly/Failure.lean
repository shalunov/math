import CohenAssembly.Generic
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenAssembly
open LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {P : N M → N M → Real M → Prop} {e : N M}
open CohenInternal
open RR.Internal.Listing.Lottery.Shift
variable {a₀ b₀ u₀ p₀ : N M} {α β γ δ ε ζ η : Fn M}
variable {X Y Z : Γ → Real M} {I J K₀ H L Q T : Γ → N M} {p : N M}

def fails (e d a b : N M) (B G x : Real M) :=
  ∃ V s, Runs a (input B G x) V ∧ Runs b (input B G x) s ∧
    Runs e (join V s) B ∧ Runs d (join V s) G ∧ MartinLof (jump (jump V)) s ∧
    ¬ TLe G (join (jump (jump V)) B)

theorem failsD (e : Num C I) (d : Num C J) (a : Num C K₀) (b : Num C L)
    (y : RV C X) (g : RV C Y) (x : RV C Z) :
    D C (fun i => fails (I i) (J i) (K₀ i) (L i) (X i) (Y i) (Z i)) := by
  apply D.exR;apply D.exR
  let v := (RV.view (IU823FO.V.last C)).up
  let s := RV.view (IU823FO.V.last C.up)
  have f := ((y.join g).join x).up.up
  have r := v.join s
  have j := jumpD (jumpD v)
  exact (Program.implementsD f a.up.up v).and ((Program.implementsD f b.up.up s).and
    ((Program.implementsD r e.up.up y.up.up).and ((Program.implementsD r d.up.up g.up.up).and
      ((mlD j s).and (D.TLe g.up.up (j.join y.up.up)).neg))))

theorem failsR (e d a b : N M) (B G : Real M) : Region M (fails e d a b B G) :=
  fun x => failsD (Num.const _) (Num.const _) (Num.const _) (Num.const _) (RV.const _) (RV.const _) x

def spreads (e d a : N M) (B G : Real M) (l i : N M) :=
  returns e d a B G l (Cyl G i) i

theorem spreads_iff (e d a : N M) (B G : Real M) (l i : N M) (x : Real M) :
    spreads e d a B G l i x ↔
      ∃ V, Runs a (input B G x) V ∧ tailSmall e d V B G l i i := by
  unfold spreads returns
  rw [show lo (Cyl G i) = i from lo_tab _ _]
  have r := sample_agrees G i
  exact ⟨fun ⟨V,g,h⟩ => ⟨V,g,fun _ a => (h _ a).change (flip r)⟩,
    fun ⟨V,g,h⟩ => ⟨V,g,fun _ a => (h _ a).change r⟩⟩

theorem spreadsD (e d a : N M) (B G : Real M) (l : N M) :
    ChoiceDef M (spreads e d a B G l) :=
  fun i x => returnsD _ _ _ _ _ x (Num.const _) (cylD (RV.const _) i) i

theorem spreads_mono (e d a : N M) (B G : Real M) (l : N M) :
    nested (spreads e d a B G l) := by
  intro i j b x f
  obtain ⟨V,r,p⟩ := (spreads_iff _ _ _ _ _ _ _ _).mp f
  exact (spreads_iff _ _ _ _ _ _ _ _).mpr ⟨V,r,fun k u => (p _ (ll b u)).longer b⟩

theorem fails.spread (f : fails e d a₀ b₀ B G x) (l : N M) :
    ∃ i, spreads e d a₀ B G l i x := by
  obtain ⟨V,s,u,_,r,_,v,h⟩ := f
  obtain ⟨j,g⟩ := failure_low r v h d l
  obtain ⟨m,b⟩ := g j (refl _)
  exact ⟨plus j m,(spreads_iff _ _ _ _ _ _ _ _).mpr ⟨V,u,fun k z =>
    (b _ (ll (leQ _ _) z)).longer (leP _ _)⟩⟩

theorem run_unique (r : Runs e x V) (p : Runs e x B) : V = B :=
  Real.by_bit fun i => out_deterministic (Implements.gives r i) (Implements.gives p i)

def safe (e d a : N M) (B G : Real M) (c i : N M) (x : Real M) :=
  ∀ n, i ≤ n → ∀ j w, chooseFirst (projection e d a c) (cp n j) B w → InCyl G w →
    ∀ m, ¬returns e d a B G (plus n (S j)) w m x

theorem safeD (e d a : N M) (B G : Real M) (c : N M) : ChoiceDef M (safe e d a B G c) := by
  intro Γ C I X i x
  apply D.allN
  let n := Num.norm (IU823FO.V.last C)
  apply D.imp (i.up.le n)
  apply D.allN;apply D.allN
  let j := (Num.norm (IU823FO.V.last C.up)).up
  let w := Num.norm (IU823FO.V.last C.up.up)
  apply D.imp (chosenD (projection_stages _ _ _ _) _ (n.up.up.cp j) w)
  apply D.imp (inCylD (RV.const _) w)
  apply D.allN
  exact (returnsD _ _ _ _ _ x.up.up.up.up (n.up.up.add j.s).up w.up
    (Num.norm (IU823FO.V.last _))).neg

theorem safe_mono (e d a : N M) (B G : Real M) (c : N M) : nested (safe e d a B G c) :=
  fun h _ p n l => p n (ll h l)

theorem fails.avoid (f : fails e d a₀ b₀ B G x) (c : N M) :
    ∃ i, safe e d a₀ B G c i x := by
  obtain ⟨V,s,u,_,r,t,v,_⟩ := f
  obtain ⟨i,g⟩ := reverse_first (projection_stages e d a₀ c) r t v
  refine ⟨i,?_⟩
  rintro n l j w q y m ⟨X,z,b⟩
  have eq := run_unique u z
  subst X
  exact g n l j w q y ⟨m,fun k h => (b k h).change ((sample_mem _).same y)⟩

end CohenAssembly
