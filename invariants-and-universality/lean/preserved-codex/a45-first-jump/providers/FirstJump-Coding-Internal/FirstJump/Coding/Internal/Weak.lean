import FirstJump.Coding.Internal.Grid
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Coding.Internal
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4200
variable {s f : Fn M} {x y r t R : Real M} {n m d i j l k : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}
open IU8114 RR.Internal RR.Internal.Rounding
variable {a b c e p q u z w B : N M} {g h : Fn M}
variable {P Q : N M → Prop} {G : Γ → Fn M}
variable {H : N M → Real M → N M → Fn M}
variable {Z : N M → Real M} {Z' : Γ → N M → Real M}

theorem abs_plus (a b c e : N M) :
    distance (plus a c) (plus b e) ≤ plus (distance a b) (distance c e) := by
  apply Energy.dist_bound
  · rw [add_swap]
    exact sum_mono (to_distance _ _) (to_distance _ _)
  rw [add_swap,distance_symm a b,distance_symm c e]
  exact sum_mono (to_distance _ _) (to_distance _ _)

theorem halves_budget (x : stretch a (S k) ≤ B) (y : stretch b (S k) ≤ B) :
    stretch (plus a b) k ≤ B := by
  rw [stretch_s] at x y
  apply cancel_stretch (n:=1)
  change stretch _ (S 0) ≤ stretch _ (S 0)
  rw [stretch_s,stretch_s,stretch_zero,stretch_zero,stretch_add,add_swap]
  exact sum_mono x y

def Test (H : N M → Real M → N M → Fn M) (Z : N M → Real M)
    (y : Real M) (n d e m k l q : N M) :=
  stretch (distance
    (dotp q (rows H Z n q m) (H n (child y d e l) q))
    (dotp q (rows H Z n q m) (H n y q))) k ≤ volume q

theorem testD {E D₀ K' L Q : Γ → N M} (a : GridDef H) (z : Vary A Z') (y : RV A Y)
    (n : Num A I) (d : Num A D₀) (e : Num A E) (m : Num A J)
    (k : Num A K') (l : Num A L) (q : Num A Q) :
    D A (fun u => Test H (Z' u) (Y u) (I u) (D₀ u) (E u) (J u) (K' u) (L u) (Q u)) :=
  let r := rowsD a z n q m
  (stretchD (absD (dotD q r (a n (childD y d e l) q)) (dotD q r (a n y q))) k).le (volumeD q)

theorem weak_rows (a : Majorant H) (z : SeqD Z) (y : Real M) (n d e m : N M) :
    ∀ k, Later (fun l => Later (Test H Z y n d e m k l)) := by
  have b : GridDef H := a.internal
  apply D.ind (r:=fun m => ∀ k, Later (fun l => Later (Test H Z y n d e m k l))) _ _ _ m
  · apply D.allN
    apply laterD
    unfold Family
    apply laterD
    unfold Family
    let k := Num.norm (V.last (base M))
    let l := Num.norm (V.last (base M).up)
    let q := Num.norm (V.last (base M).up.up)
    exact testD b z.fixed (RV.const _) (Num.const _) (Num.const _) (Num.const _)
      (Num.norm (V.root M)).up.up.up k.up.up l.up q
  · intro k
    apply Later.always; intro l; apply Later.always; intro q
    unfold Test
    rw [rows_zero b z,dot_zero,dot_zero, distance,(IU823FO.cut_le _ _).mpr (refl _),
      p0,zero_stretch]
    exact zle _
  intro m ih k
  obtain ⟨b₀,h₀⟩ := a.weak n y (Z m) (S k)
  obtain ⟨b₁,h₁⟩ := ih (S k)
  refine ⟨plus b₀ b₁,fun l hl => ?_⟩
  have t := h₀ _ (child_near y d e (ll (leP _ _) hl))
  apply ((h₁ l (ll (leQ _ _) hl)).both t).map
  intro q hq
  unfold Test
  rw [rows_s b z,dot_add (rows_in b z _ _ _) (b.row _ _ _) (b.row _ _ _),
      dot_add (rows_in b z _ _ _) (b.row _ _ _) (b.row _ _ _)]
  exact ll (stretch_mono _ (abs_plus _ _ _ _)) (halves_budget hq.1 hq.2)

def cross (q : N M) (f g a b : Fn M) := plus (dotp q f a) (dotp q g b)

def LowCross (q : N M) (f g a b : Fn M) :=
  cross q f g a b ≤ plus (cross q f g b a) (volume q)

theorem crossD {U V : Γ → Fn M} (q : Num A I) (f : FnV A F) (g : FnV A G)
    (a : FnV A U) (b : FnV A V) :
    D A (fun z => LowCross (I z) (F z) (G z) (U z) (V z)) :=
  ((dotD q f a).add (dotD q g b)).le (((dotD q f b).add (dotD q g a)).add (volumeD q))

theorem weak_cross (a : Majorant H) (z : SeqD Z) (y : Real M) (n d e m : N M) :
    Later fun l => Later fun q => LowCross q (rows H Z n q m) (rows H (fun _ => y) n q m)
      (H n (child y d e l) q) (H n y q) := by
  apply ((weak_rows a z y n d e m (S 0)).both
    (weak_rows (Z:=fun _ => y) a (constSeq y) y n d e m (S 0))).map
  intro l hl
  apply (hl.1.both hl.2).map
  intro q hq
  have u := halves_budget hq.1 hq.2
  rw [stretch_zero,distance_symm (dotp _ (rows _ (fun _ => y) _ _ _) _)] at u
  exact ll (to_distance _ _) (monoR _ (ll (abs_plus _ _ _ _) u))

end FirstJump.Coding.Internal
