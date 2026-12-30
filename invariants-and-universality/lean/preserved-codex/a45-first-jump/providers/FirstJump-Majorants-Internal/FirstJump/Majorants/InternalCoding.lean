import FirstJump.Majorants.InternalGrid
/-! The receiver of FirstJump.Coding.Internal, with the exact mean bound
and continuous fixed-column tests proved from internal Family. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Majorants.Internal.L2
universe u
variable {M : Model.{u}}
open Classical RR.Internal Computes Consumer Chart Listing.Lottery Listing.Lottery.Shift Listing.Lottery.Shift.Energy
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {I J K : Γ → N M} {i j k : N M} {X Y : Γ → Real M}
variable {m n x y z w a c h d l r s t p q : N M} {E b U Z α β : Real M} {f g : Fn M}

variable {F H T U : Real M → N M} {P : Real M → Prop} {c : Coins m}

open FirstJump.Coding.Internal (Majorant GridDef Weak Later dotp)
variable {G : Real M → Fn M} {lev row : Fn M} {b₀ : Real M → Real M}

theorem late_shift (k : N M) : Later (fun q => stretch q k ≤ pow q) := by
  refine ⟨plus (S k) k,fun q l => ?_⟩
  obtain ⟨d,rfl⟩ := apart l
  apply D.ind (r:=fun d => stretch (plus (plus (S k) k) d) k ≤ pow (plus (plus (S k) k) d))
    _ _ _ d
  · let i := (Num.const (plus (S k) k)).add (Num.norm (V.root M))
    exact (stretchD i (Num.const _)).le (stretchD (Num.const _) i)
  · rw [p0,pow,stretch_assoc 1,stretch_s 1]
    exact stretch_mono _ (sum_mono (Sle.mpr (Cubical.depth_large k)) (.inr (Cubical.depth_large _)))
  intro d t
  rw [ps,Cubical.up_unit,pow,pow,stretch_s]
  have r : k ≤ plus (plus (S k) k) d := ll (leQ _ _) (leP _ _)
  exact sum_mono t (FirstJump.Coding.Internal.scale_order 1 r)

theorem grid_project (v : Brackets g) (u : Coherent g) (h : N M)
    (w : Measured T) (t : Energy.Window d T) (z : ∀ x, T x ≤ pow q)
    (l : d ≤ q) (e : stretch q k ≤ pow q) :
    Approx (dot (list q) (approx g h d q) T) (dot (list q) (approx g h q q) T)
      k (unit (pow q) q) := by
  apply Within.more ((project (list q) v u h q w t l (refl _)).scale k)
  rw [← mul_stretch]
  have x := Energy.mass_mono (list q) w (constM (pow q)) z
  rw [mass_const] at x
  exact ll (mul_le e _) (left_mono _ x)

theorem grid_pair (ad : AD M) (v : Brackets g) (u : Coherent g) (w : Rounding.Cube g)
    (z : Fn M) (zv : Brackets z) (zu : Coherent z) (zw : Rounding.Cube z) (h k : N M) :
    ∃ l, ∀ {f : Fn M}, Brackets f → Coherent f → Rounding.Cube f →
      Reads (Chart.record g) (Chart.record f) l → Later fun q =>
      Approx (dot (list q) (approx g h q q) (approx z h q q))
        (dot (list q) (approx f h q q) (approx z h q q)) k (unit (pow q) q) := by
  let a := S (S k)
  let b := S (S a)
  obtain ⟨d,t⟩ := strong_cauchy ad zv zu zw h (ev a)
  obtain ⟨l,e⟩ := coarse v h d 0 b
  obtain ⟨j,r⟩ := late_shift b
  let s := S (S (S (S (ev a))))
  let y := S (S (plus b 0))
  refine ⟨l,fun {f} v₀ u₀ w₀ m => ⟨plus (plus d s) (plus y j),fun q p => ?_⟩⟩
  have x := ll (leP (plus d s) (plus y j)) p
  have i := ll (leQ (plus d s) (plus y j)) p
  have dn := ll (leP d s) x
  have sq := ll (leQ d s) x
  have yq := ll (leP y j) i
  have rq := r q (ll (leQ y j) i)
  let c := list q
  have h₁ := t q d dn (refl _) q sq c (refl _) dn
  have h₂ := t d q (refl _) dn q sq c dn (refl _)
  have T₀ : Measured (approx z h q q) := approxM zv.inside _ _ _
  have T : Measured (approx z h d q) := approxM zv.inside _ _ _
  have W := approxW z h d q
  have Z := approx_cap zw h d q
  have g₀ := test_transfer c T₀ T (approxM v.inside h q q) (approx_cap w _ _ _) h₁
  have f₀ := test_transfer c T T₀ (approxM v₀.inside h q q) (approx_cap w₀ _ _ _) h₂
  have mid := e v₀ m q yq c T (fun x => by rw [stretch_zero];exact Z x)
  exact Approx.three g₀ (Approx.three (Within.sym (grid_project v u h T W Z dn rq))
    mid (grid_project v₀ u₀ h T W Z dn rq)) f₀

theorem grid_majorant (ad : AD M) (gdef : Graph G) (cont : Continuous G)
    (r : Inside row) (idx : ∀ n, lev (row n) = n)
    (s : ∀ x, Family E lev (b₀ x) (G x)) : Majorant (grid G row) := by
  refine ⟨grid_def gdef r,fun n x q i _ => approx_cap (s x).cube _ _ _ _,?_,?_⟩
  · intro n x
    refine ⟨0,fun q _ => ?_⟩
    have v := s x
    have b := v.root (row n)
    rw [idx] at b
    exact exact_root (list q) v.valid v.coherent b q (refl _)
  intro n y z k
  have a := s y
  have b := s z
  obtain ⟨l,t⟩ := grid_pair ad a.valid a.coherent a.cube _ b.valid b.coherent b.cube (row n) k
  obtain ⟨m,d⟩ := cont y l
  refine ⟨m,fun x j => ?_⟩
  have c := s x
  obtain ⟨q₀,p⟩ := t c.valid c.coherent c.cube (d x j)
  refine ⟨q₀,fun q w => ?_⟩
  have f := dist_of_approx (Within.sym (p q w))
  rw [unit,power_left,power_left] at f
  exact f

theorem coding_clock (ad : AD M) (gdef : Graph G) (cont : Continuous G)
    (r : Inside row) (idx : ∀ n, lev (row n) = n)
    (s : ∀ x, Family E lev (b₀ x) (G x)) :
    FirstJump.Coding.Internal.Clock (FirstJump.Coding.Internal.plan (grid G row)) :=
  (FirstJump.Coding.Internal.coding (grid_majorant ad gdef cont r idx s)).1

end FirstJump.Majorants.Internal.L2
