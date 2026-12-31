import MartinLR.Grid.Tests
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule
open Computes
variable {U X Y : Real M}

theorem mulPC {o : Fn M} (a : Computes o f) (b : Computes o g) :
    Computes o (fun i => f i*g i) :=
  a.loop (s:=fun i _ j => plus j (g i)) (kon 0) (ident.right.right.add (b.ap ident.left))

theorem level_length {w : N M} (u : Level n w) : lo w = n := by
  obtain ⟨a,rfl⟩ := u
  rw [Cyl,lo_tab]

theorem row_bound (h : ∀ w, Mark U k w → Level n w) (c : x*IU821FO.charge U k n ≤ pow n)
    (m : N M) : x*IU821FO.charge U k m ≤ pow m := by
  rcases total n m with e|e
  · obtain ⟨z,rfl⟩ := apart e
    have v : IU821FO.charge U k (plus n z) ≤ IU821FO.size (stage U k n) (plus n z) := by
      apply size_mono (stageR U k _) (stageR U k _) _
      rintro a ⟨w,_,u,t⟩
      exact ⟨w,Or.inl (level_length (h w u)),u,t⟩
    rw [size_scale (stageR _ _ _) (stageL _ _ _) _,←power_left,mul_eq] at v
    apply ll (mul_lle _ v)
    rw [show ∀ a b c : N M, a*(b*c) = a*c*b from fun _ _ _ => by grind,plus_eq,powPlus]
    exact mul_rle c _
  have v : IU821FO.charge U k m = 0 := by
    apply Card.value
    apply Card.zero
    rintro w ⟨_,_,u,b,g,_⟩
    rw [level_length (h u g)] at b
    exact nlt b e
  rw [v,←mul_eq,times_zero]
  exact zle _

theorem inj_card (l : Lists (Level n) (pow n) f) (u : Inside f)
    {P : N M → Prop} (d : LocalPred M P)
    (h : ∀ w, Mark U k w → ∃ i, i < pow n ∧ P i ∧ f i = w) :
    IU821FO.charge U k n ≤ sigma (pow n) (fun i => bit (P i)) := by
  have lift (w : N M) (v : Hit U k n w) : ∃ i, i < pow n ∧ P i ∧ f i = w := by
    obtain ⟨a,rfl,t,_,y,z⟩ := v
    obtain ⟨i,r,b,rfl⟩ := h t y
    obtain ⟨c,e⟩ := l.has r
    rw [e] at z
    exact ⟨i,r,b,e.trans (cyl_eq (agreeCyl z))⟩
  change _ ≤ sigma (pow n) (fun i => if P i then 1 else 0)
  rw [tally_eq]
  refine (hit_count U k n).le (tally_card d _) (index_in u (pow n)) ?_ ?_
  · intro w e
    obtain ⟨i,r,b,v⟩ := lift _ e
    obtain ⟨hi,he⟩ := l.recovers (hit_level e)
    have eq := l.1 _ _ hi r (he.trans v.symm)
    exact ⟨eq.symm ▸ b,hi⟩
  intro i j a b e
  exact (l.recovers (hit_level a)).2.symm.trans
    ((congrArg f e).trans (l.recovers (hit_level b)).2)

theorem large_values (u : Inside f) (v : 0 < q)
    (h : sigma n f ≤ b*q) (t : N M) :
    sigma n (fun i => bit (q < t*f i)) ≤ t*b := by
  have a : LocalPred M (fun i => q < t*f i) := fun i =>
    (Num.const _).lt (timesD (Num.const _) ((FnV.fixed u).call i))
  have p := pos_in (P:=fun i => q < t*f i) a
  have s := sigma_mono (n:=n) (fnProd p (inside_const q))
    (fnProd (inside_const t) u) (by
      intro i _
      by_cases r : q < t*f i
      · rw [bit_eq r,←mul_eq 1 q,times_comm,times_one]
        exact le_of_lt r
      rw [bit_ne r,←mul_eq 0 q,times0]
      exact zle _)
  rw [sum_rmul p,sum_lmul _ u] at s
  apply dropR v
  exact ll s (ll (mul_lle _ h) (Or.inl (by grind)))

/-- A uniform table of leaf reports. Entries are indexed by call number
    and word-list position. Empty rows can be filled by zero scores. -/
structure LeafReport (X : Real M) where
  len : Fn M
  exp : Fn M
  den : Fn M
  word : Fn M
  num : Fn M
  lenPC : Computes (IU823FO.bit X) len
  expPC : Computes (IU823FO.bit X) exp
  denPC : Computes (IU823FO.bit X) den
  wordPC : Computes (IU823FO.bit X) word
  numPC : Computes (IU823FO.bit X) num

namespace LeafReport
variable (R : LeafReport X)
def scores (i j : N M) := R.num (cp i j)
def words (i j : N M) := R.word (cp i j)
def High (i j : N M) := R.den i < pow (R.exp i)*R.scores i j
def emit (z : N M) :=
  if hi z < pow (R.len (lo z)) ∧ R.den (lo z) < pow (R.exp (lo z))*R.num z
  then cp 1 (R.word z) else 0

theorem emitPC : Computes (IU823FO.bit X) R.emit := by
  apply (((Check.lt ident.right (powerPC (R.lenPC.ap ident.left))).both
    (Check.lt (R.denPC.ap ident.left) (mulPC (powerPC (R.expPC.ap ident.left)) R.numPC))).choose
      ((kon 1).pair R.wordPC) (kon 0)).cong
  intro i
  unfold emit
  split <;> simp_all

theorem emits (h : Enumerates R.emit U) (i w : N M) :
    Mark U i w ↔ ∃ j, j < pow (R.len i) ∧ R.High i j ∧ R.words i j = w := by
  rw [h]
  simp only [emit,lo_cp,hi_cp]
  constructor
  · rintro ⟨j,e⟩
    split at e
    · rename_i l
      exact ⟨j,l.1,l.2,(cp_inj e).2⟩
    exact (tagged_ne _ e).elim
  rintro ⟨j,a,b,rfl⟩
  exact ⟨j,ite_eq_left (And.intro a b)⟩

def Valid (i : N M) := (∀ j, j < pow (R.len i) → ¬R.High i j) ∨
  (Lists (Level (R.len i)) (pow (R.len i)) (R.words i) ∧ 0 < R.den i ∧
    ∃ h, 8*(i+R.exp i+h+4) ≤ R.len i ∧
      sigma (pow (R.len i)) (R.scores i) ≤ pow h * R.den i)

theorem price (h : Enumerates R.emit U) (v : ∀ i, R.Valid i) : Price U := by
  intro m i b n
  rcases v i with z|⟨l,d,k,e,w⟩
  · have c : IU821FO.charge U i n = 0 := by
      apply Card.value
      apply Card.zero
      rintro _ ⟨_,_,y,_,o,_⟩
      obtain ⟨j,t,u,_⟩ := (R.emits h i y).mp o
      exact z _ t u
    rw [c,←mul_eq,times_zero]
    exact zle _
  have a : Inside (R.scores i) :=
    graph_exists ((FnV.fixed R.numPC.1).call ((Num.const i).cp (Num.norm (V.root M))))
  have r : Inside (R.words i) :=
    graph_exists ((FnV.fixed R.wordPC.1).call ((Num.const i).cp (Num.norm (V.root M))))
  have y : LocalPred M (R.High i) := fun j =>
    (Num.const _).lt (timesD (Num.const _) ((FnV.fixed a).call j))
  have g := inj_card l r y (U:=U) (k:=i) (fun w => (R.emits h i w).mp)
  have p := ll g (large_values a d w (pow (R.exp i)))
  apply row_bound (n:=R.len i) (fun t ht => by
    obtain ⟨j,r,_,rfl⟩ := (R.emits h i t).mp ht
    exact l.has r)
  · apply ll (mul_lle _ p)
    rw [←powPlus,←powPlus]
    apply mpow
    apply ll _ e
    obtain ⟨b',g'⟩ := apart (ll (le_of_lt (natLTpow m)) b)
    rw [g',plus_eq,succ_add]
    exact slack (6*m+8*b'+7*R.exp (m+b')+7*k+31) (by grind)

theorem eventual_success (z : MartinLof X Y) (v : ∀ i, R.Valid i) :
    ∃ a, ∀ i, a ≤ i → ∀ j, j < pow (R.len i) → R.words i j = Cyl Y (R.len i) →
      pow (R.exp i) * R.scores i j ≤ R.den i := by
  obtain ⟨U,h⟩ := represents R.emitPC.1
  obtain ⟨a,e⟩ := eventual z R.emitPC h (R.price h v)
  refine ⟨a,fun i hi j hj t => (total _ _).resolve_right ?_⟩
  intro b
  exact e i hi ⟨_,(R.emits h i _).mpr ⟨j,hj,b,t⟩,own Y _⟩
end LeafReport
end Schedule

end MartinLR.Grid
