import RR.ModelFiniteExtraction

/-! Strict cut and finite packing calculations for the fair open law
record. No passage to standard points or real-valued external measures. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.OpenMass
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {X Y Z U V W b : Real M} {q p : Op M} {e d m n a t u v r : N M}

def chain (q p : Op M) : Op M where
  live z :=
    let h := cp (lo z) (lo (hi z))
    q.live h ∧ Batch p (q.need h) (lo (hi (hi z))) (hi (hi (hi z)))
  need z := hi (hi (hi z))
  test := by
    have h := ident (o:=Null M) |>.left.pair ident.right.left
    exact (q.test.pre h).both (batchPC p (q.asks.ap h) ident.right.right.left ident.right.right.right)
  asks := ident.right.right.right

theorem chain_run (q p : Op M) (X : Real M) :
    Listing.run (chain q p) X = Listing.run q (Listing.run p X) := by
  apply Real.by_mem
  intro i
  rw [← bit_one,← bit_one,listed,listed]
  simp only [Hits,Fires,chain,lo_cp,hi_cp]
  constructor
  · rintro ⟨t,⟨h,a⟩,w⟩
    exact ⟨lo t,h,(batch_iff _ _ _).mpr ⟨_,_,a,w⟩⟩
  rintro ⟨d,h,a⟩
  obtain ⟨t,w,z,y⟩ := (batch_iff _ _ _).mp a
  exact ⟨cp d (cp t w),by simp only [lo_cp,hi_cp]; exact ⟨⟨h,z⟩,y⟩⟩

theorem through (u : Below Z Y) (v : Below Y X) : Below Z X := by
  obtain ⟨q,rfl⟩ := u
  obtain ⟨p,rfl⟩ := v
  exact ⟨_,chain_run q p X⟩

def AtMost (U : Real M) (i t a : N M) :=
  ∀ n, stretch (charge U i n) t ≤ stretch a n

theorem costD (U : Real M) (h : Num A i) (t : N M) (l : Num A j) :
    D A (fun z => AtMost U (i z) t (j z)) := by
  apply D.allN
  let d := Num.norm (V.last A)
  exact (stretchD (chargeD (RV.const U) h.up d) (Num.const _)).le (stretchD l.up d)

theorem full (U : Real M) (i t : N M) : AtMost U i t (pow t) := by
  intro n
  rw [scaled_pow]
  exact stretch_mono _ (charge_le _ _ _)

theorem over (z : ¬AtMost U e t a) :
    ∃ n, stretch a n < stretch (charge U e n) t := by
  obtain ⟨n,h⟩ := Classical.not_forall.mp z
  exact ⟨n,(total _ _).resolve_left h⟩

theorem edge_ge (U : Real M) (e n : N M) : charge U e n ≤ edge U e n := by
  apply (total _ _).resolve_right
  exact fun h => (edge_spec U e n).2 ⟨n,stretch_mono n (Sle.mpr h)⟩

theorem strict_mass (b U : Real M) (e a t : N M) :
    BoundAt (law b U) (row e) 1 a t ↔ ¬AtMost U e t a := by
  rw [law,lower_at (rows_brackets b U)]
  simp only [credit,debt,sign,Chart.exponent,Chart.row,rows,lo_cp,hi_cp,div_odd,ite_eq_right nz,
    ite_true,zero_stretch,stretch_zero,zp,p0]
  constructor
  · rintro ⟨m,h⟩ cap
    obtain ⟨n,w⟩ := (edge_spec U e m).1
    have q := stretch_mono t w
    rw [stretch_swap,stretch_swap (charge _ _ _)] at q
    have g := ll q (stretch_mono m (cap n))
    rw [stretch_swap a] at g
    exact nlt g (stretch_lt n h)
  intro y
  obtain ⟨n,h⟩ := over y
  exact ⟨n,tll h (stretch_mono _ (edge_ge _ _ _))⟩

theorem project (U : Real M) (i : N M) :
    ∃ W, (∀ x, OpenAt W 0 x ↔ OpenAt U i x) ∧
      (∀ n x, stage W 0 n x ↔ stage U i n x) := by
  obtain ⟨W,h⟩ := mark_set (fun _ w => Mark U i w)
    (markD (RV.const _) (Num.const _) (Num.norm (V.root M)).hi)
  exact ⟨W,by simp only [OpenAt,h,implies_true],by simp only [stage,h,implies_true]⟩

theorem covering (h : ∀ x, stage U u n x → OpenAt W e x) :
    ∃ m, ∀ x, stage U u n x → stage W e m x := by
  obtain ⟨Y,_,y⟩ := project U u
  obtain ⟨Z,j,z⟩ := project W e
  obtain ⟨m,t⟩ := finite_cover (U:=Y) (V:=Z) (m:=n) (fun x a => (j x).mpr (h x ((y _ x).mp a)))
  exact ⟨m,fun x a => (z _ x).mp (t _ ((y _ x).mpr a))⟩

theorem mono (h : ∀ x, OpenAt U u x → OpenAt W e x) (z : AtMost W e t a) :
    AtMost U u t a := by
  intro n
  obtain ⟨m,l⟩ := covering (U:=U) (u:=u) (W:=W) (e:=e) (n:=n) (fun x v => h x (stage_open x v))
  have b := size_mono (stageR U u n) (stageR W e (plus n m)) (plus n m)
    (fun x v => stage_mono (leQ _ _) _ (l x v))
  rw [size_scale (stageR _ _ _) (stageL _ _ _)] at b
  have y := ll (stretch_mono t b) (z (plus n m))
  rw [stretch_swap,stretch_assoc] at y
  exact cancel_stretch y

theorem pack (h : ∀ x, OpenAt U u x → OpenAt W e x)
    (g : ∀ x, OpenAt V v x → OpenAt W e x)
    (l : ∀ x, OpenAt U u x → OpenAt V v x → False) (z : AtMost W e t a) (n : N M) :
    stretch (plus (charge U u n) (charge V v n)) t ≤ stretch a n := by
  obtain ⟨m,p⟩ := covering (U:=U) (u:=u) (W:=W) (e:=e) (n:=n) (fun x b => h x (stage_open x b))
  obtain ⟨k,q⟩ := covering (U:=V) (u:=v) (W:=W) (e:=e) (n:=n) (fun x b => g x (stage_open x b))
  let d := plus m k
  let T := fun x => stage U u n x ∨ stage V v n x
  have f : Region M T := fun x => (stageR _ _ _ x).or (stageR _ _ _ x)
  have c : Local n T := fun x y i s => s.imp (stageL _ _ _ x y i) (stageL _ _ _ x y i)
  have b := size_mono f (stageR W e (plus n d)) (plus n d) (by
    intro x s
    rcases s with s|s
    · exact stage_mono (ll (leP m k) (leQ _ _)) _ (p x s)
    exact stage_mono (ll (leQ m k) (leQ _ _)) _ (q x s))
  rw [size_scale f c,size_add (stageR U u n) (stageR V v n) (stageL _ _ _)
    (fun x y r => l x (stage_open _ y) (stage_open _ r)) (fun _ => Iff.rfl)] at b
  have j := ll (stretch_mono t b) (z (plus n d))
  rw [stretch_swap,stretch_assoc a n d] at j
  exact cancel_stretch j

theorem residue (h : ∀ x, OpenAt U u x → OpenAt W e x)
    (g : ∀ x, OpenAt V v x → OpenAt W e x)
    (l : ∀ x, OpenAt U u x → OpenAt V v x → False)
    (z : AtMost W e t (S a)) (w : ¬AtMost U u t a) : AtMost V v t 1 := by
  obtain ⟨m,b⟩ := over w
  intro n
  have y := reaches_later (B:=U) (j:=u) (k:=t) (b:=a) (.inr b) (leP m n)
  have s := pack h g l z (plus m n)
  rw [stretch_add,show S a = plus a 1 by rw [show (1:N M) = S 0 from rfl,ps,p0],stretch_add] at s
  have j := drop_add (ll (monoL _ y) s)
  have r := size_mono (stageR V v n) (stageR V v (plus n m)) (plus n m) (stage_mono (leP _ _))
  rw [size_scale (stageR _ _ _) (stageL _ _ _),comm n m] at r
  have k := ll (stretch_mono t r) j
  rw [stretch_swap,comm m n,stretch_assoc] at k
  exact cancel_stretch k

end RR.Internal.OpenMass
