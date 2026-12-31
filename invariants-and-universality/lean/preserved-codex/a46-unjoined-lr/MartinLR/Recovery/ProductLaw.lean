import MartinLR.Recovery.ProductEdge
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

namespace Triangle
open RR.Internal.Rounding RR.Internal.Cubical
variable {p q u v h l L R X Y Z B : N M}
local infixl:65 " +ₙ " => plus
local infixl:70 " *ₙ " => times

open RR.Internal.Reading RR.Internal.Listing.Lottery.Shift
def ProductImage (r s : Real M) (P : Real M → Prop) (z : Real M) :=
  ∃ x y, Move (evenPart (evenPart z)) (oddPart (evenPart z)) x r ∧
    Move (evenPart (evenPart z)) (oddPart (evenPart z)) y s ∧ P (join (join x y) (oddPart z))

theorem productD {F : N M → Real M → Prop} (d : ChoiceDef M F) (r s : Real M) :
    ChoiceDef M (fun n => ProductImage r s (F n)) := by
  intro Γ A n c u t
  apply D.exR
  apply D.exR
  let x := (RV.view (V.last A)).up
  let y := RV.view (V.last A.up)
  let a := evenD (evenD t.up.up)
  let b := oddD (evenD t.up.up)
  exact (moveD a b x (RV.const _)).and ((moveD a b y (RV.const _)).and
    (d u.up.up ((x.join y).join (oddD t.up.up))))

theorem counted_image {F : N M → N M → Prop} (e : SeqDef M F)
    (b : ∀ i w, F i w → Level n w) (a : ∀ i, count (F i) ≤ pow k)
    (d : Region M P) (l : Local n P) (t : Thin P (k +ₙ j))
    (u : ∀ z, Q z → ∃ y, P y ∧ F (Cyl y n) (Cyl z n)) :
    Thin Q j := by
  have g := clopen_price d l t
  obtain ⟨p,y⟩ := size_card d n
  let G := fun i => F (val M p i)
  have v : SeqDef M G := fun i w => e (Num.val (V.const _) i) w
  have s (i w) (f : G i w) : Level n w := b _ _ f
  let B := Rows G (size P n)
  let A := fun c => B (Cyl c n)
  have r : Region M A := fun c => SeqDef.rows v (Num.const _) (cylD c (Num.const _))
  have z : Local n A := by
    intro x y p f
    unfold A
    rw [←cyl_eq p]
    exact f
  have w : size A n ≤ count B := by
    apply (size_card r _).subset (rows_card v s _)
    rintro _ ⟨i,rfl,f⟩
    exact f
  have q : Thin A j := by
    apply clopen_thin r z
    apply ll (stretch_mono j (ll w (row_bound v s (k:=k) (fun _ => a _) _)))
    rwa [←stretch_assoc]
  apply q.sub
  intro c f
  obtain ⟨x,p',m'⟩ := u c f
  obtain ⟨i,l',g'⟩ := (y.2 (Cyl x n)).mp ⟨_,rfl,p'⟩
  exact ⟨i,l',show F (val M p i) _ from g'.symm ▸ m'⟩

theorem product_clopen (h : Separated i r s ∨ Separated i s r)
    (d : Region M P) (l : Local n P) (t : Thin P (cap i +ₙ j)) :
    Thin (ProductImage r s P) j := by
  let k := i +ₙ n
  have l' : Local (ev (ev k)) P := fun _ _ b => l _ _ (b.mono
    (ll (leQ ..) (ll (leP ..) (leP ..))))
  apply counted_image (prod_edgeD r s k) (fun _ _ v => v.1)
    (fun w => ll (prod_bound h (leP i n) w) (le_of_lt (depth_large _))) d l' t
  rintro z ⟨x,y,u,v,e⟩
  exact ⟨_,e,by simpa only [join_parts] using edge_of_triple k (oddPart z) u v⟩

theorem product_thin (ad : AD M) (h : Separated i r s ∨ Separated i s r)
    (t : Thin P (cap i +ₙ S j)) : Thin (ProductImage r s P) j := by
  obtain ⟨U,d,e⟩ := t
  let k := cap i +ₙ S j
  let T := fun n => stage U k n
  have l : nested (fun n => ProductImage r s (T n)) := by
    rintro _ _ a _ ⟨x,y,u,v,w⟩
    exact ⟨x,y,u,v,stage_mono a _ w⟩
  have m : ChoiceDef M T := fun n x => stageD (RV.const _) (Num.const _) n x
  have v (n) : Thin (ProductImage r s (T n)) (S j) :=
    product_clopen h (stageR _ _ _) (stageL _ _ _) ⟨U,d,fun x q => stage_open _ q⟩
  apply (Hidden.exhaustion ad (productD m r s) l v).sub
  rintro c ⟨x,y,u,w,f⟩
  obtain ⟨n,z⟩ := (covered ..).mp (e _ f)
  exact ⟨n,x,y,u,w,z⟩
end Triangle
end MartinLR.Recovery
