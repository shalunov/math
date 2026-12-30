import FirstJump.Scalar.Internal.Mass
import YuRelation
import YuUniversal
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Scalar.Internal
universe u
variable {M : Model.{u}}
open Classical RR.Internal.Rounding RR.Internal.Energy RR.Internal.Cubical
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
variable {Γ : Type u} {A : Ctx M Γ} {i j k l : Γ → N M}
variable {a b c d e f g h m n p q r s t x y z u₀ v₀ : N M}
variable {X Y Z R T W V U : Real M}

open Computes Oracle
variable {O : Real M} {o α β γ δ θ : Fn M}


theorem coded_graph (R T : Real M) :
    ∃ G : M.obj, Typed M G ∧ Total M G ∧ ∀ X Y, Rel G X Y ↔ Graph R T X Y := by
  let C := M.power M.omega
  let P := fun z => ∃ X Y : Real M, z = M.ordered X.v Y.v ∧ Graph R T X Y
  have d : D (base M) P := by
    apply D.exR;apply D.exR
    let a := (RV.view (V.last (base M))).up
    let b := RV.view (V.last (base M).up)
    exact ((V.root M).up.up.eq (a.v.ord b.v)).and (graphD (RV.const _) (RV.const _) a b)
  obtain ⟨G,h⟩ := sep (M.power (M.power C)) d
  have e (z) : M.mem z G ↔ P z := by
    rw [h]
    refine ⟨And.right,fun t => ⟨?_,t⟩⟩
    obtain ⟨X,Y,rfl,_⟩ := t
    exact pair_bound ((M.power_spec _ _).mpr X.sub) ((M.power_spec _ _).mpr Y.sub)
  have q (X Y : Real M) : Rel G X Y ↔ Graph R T X Y := by
    rw [Rel,e]
    refine ⟨?_,fun a => ⟨_,_,rfl,a⟩⟩
    rintro ⟨A,B,f,g⟩
    obtain ⟨u,v⟩ := op_inj (M:=M) f
    rwa [Real.ext u,Real.ext v]
  refine ⟨G,?_,?_,q⟩
  · intro z p
    obtain ⟨X,Y,w,_⟩ := (e z).mp p
    exact ⟨X,Y,w⟩
  intro X
  obtain ⟨Y,v⟩ := total_image R T X
  exact ⟨Y,(q _ _).mpr v⟩

theorem mulPC (u : Computes o α) (v : Computes o β) :
    Computes o (fun i => α i ⊠ β i) :=
  loop (s:=fun i => addRow (fun _ => α i)) v (kon 0) (ident.right.right.add (u.ap ident.left))

theorem scalePC (v : Computes o α) : Computes o (fun i => scale (α i)) := by
  have p := mulPC (mulPC v v) v
  have q := p.add p
  exact (q.add q).add (q.add q)

theorem numeratorPC (v : Computes o α) (a : Computes o β) (b : Computes o γ)
    (c : Computes o δ) : Computes o (fun i => numerator (α i) (β i) (γ i) (δ i)) :=
  (mulPC c (scalePC v)).add (mulPC (mulPC c (v.cut c)) ((mulPC a v).add (mulPC c b)))

theorem boxPC (v : Computes o α) (a : Computes o β) (b : Computes o γ)
    (c : Computes o δ) (w : Computes o θ) :
    Check o (fun i => Box (α i) (β i) (γ i) (δ i) (θ i)) :=
  (Check.le (numeratorPC v a b c) (mulPC w.succ (scalePC v))).both
    (Check.le (mulPC w (scalePC v)) (numeratorPC v a.succ b.succ c.succ))

theorem rankPC (a : Computes o (bit X)) (b : Computes o α) :
    Computes o (fun i => rank X (α i)) := by
  have w := ident (o:=o) |>.right.right
  exact loop (s:=fun _ => appendBit X) b (kon 0)
    ((a.ap ident.right.left).ifz (w.add w) (w.add w).succ)

theorem numberPC (a : Computes o α) (b : Computes o β) :
    Computes o (fun i => rank (sample (β i)) (α i)) := by
  have w := ident (o:=o) |>.right.right
  exact loop (s:=fun i => appendBit (sample (β i))) a (kon 0)
    ((samplePC (b.ap ident.left) ident.right.left).ifz (w.add w) (w.add w).succ)

theorem cellPC (a : TLe R O) (b : TLe T O) (c : Computes (bit O) α)
    (v : Computes (bit O) β) (w : Computes (bit O) γ) :
    Check (bit O) (fun i => Cell R T (sample (β i)) (sample (γ i)) (α i)) :=
  boxPC (shiftPC (kon _) c) (rankPC a c) (rankPC b c) (numberPC c v) (numberPC c w)

/-- true quantifies over preimages and false quantifies over images. -/
def link (f : Bool) (R T X Y : Real M) (n : N M) :=
  if f then Cell R T X Y n else Cell R T Y X n

def Pass (f : Bool) (R T O : Real M) (e j n : N M) (Y : Real M) :=
  ∀ X, link f R T X Y n → Seen O e j n X

theorem link_local (f : Bool) (a : Agree X Z n) (b : Agree Y W n) :
    link f R T X Y n ↔ link f R T Z W n := by
  unfold link Cell
  rw [rank_agree a,rank_agree b]

theorem link_down {f : Bool} (v : m ≤ n) (h : link f R T X Y n) : link f R T X Y m := by
  cases f <;> simp only [link,Bool.false_eq_true,ite_false,ite_true] at * <;> exact cell_mono v h

theorem linkD {r t x y : Γ → Real M} (f : Bool) (a : RV A r) (b : RV A t)
    (c : RV A x) (d : RV A y) (p : Num A i) :
    D A (fun z => link f (r z) (t z) (x z) (y z) (i z)) := by
  cases f
  · exact cellD a b d c p
  exact cellD a b c d p

theorem passR (f : Bool) (R T O : Real M) (e j n : N M) :
    Region M (Pass f R T O e j n) := by
  intro Γ A y v
  apply allR
  let x := RV.view (V.last A)
  exact (linkD f (RV.const _) (RV.const _) x v.up (Num.const _)).imp
    (seenD O (Num.const _) (Num.const _) (Num.const _) x)

theorem passL (f : Bool) (R T O : Real M) (e j n : N M) : Local n (Pass f R T O e j n) :=
  fun _ _ a h X v => h X ((link_local f (fun _ _ => rfl) a).mpr v)

theorem pass_mono {f : Bool} (v : m ≤ n) (h : Pass f R T O e p m Y) : Pass f R T O e p n Y :=
  fun X a => seen_mono v (h X (link_down v a))

theorem pass_iff (f : Bool) (R T O Y : Real M) (e j n : N M) :
    Pass f R T O e j n Y ↔ ∀ w, w < S (lastWord n) →
      (link f R T (sample w) Y n → Seen O e j n (sample w)) := by
  constructor
  · exact fun h w _ => h _
  intro h X v
  have a := agreeCyl (sample_mem (Cyl X n))
  have b := h _ (ltS.mpr (level_le n _ ⟨X,rfl⟩)) ((link_local f a (fun _ _ => rfl)).mp v)
  exact seenL _ _ _ _ _ X (fun i l => (a i l).symm) b

theorem check_imp {P Q : N M → Prop} (p : Check o P) (q : Check o Q) :
    Check o (fun i => P i → Q i) :=
  (p.both q.neg).neg.congr fun _ =>
    ⟨fun h a => not_not.mp (fun b => h ⟨a,b⟩), fun h ⟨a,b⟩ => b (h a)⟩

theorem passPC (f : Bool) (a : TLe R O) (b : TLe T O) (e : N M)
    (u : Computes (bit O) α) (v : Computes (bit O) β) (w : Computes (bit O) γ) :
    Check (bit O) (fun i => Pass f R T O e (α i) (β i) (sample (γ i))) := by
  apply Check.congr _ fun i => (pass_iff _ _ _ _ _ _ _ _).symm
  apply checkEvery (T:=fun i z => link f R T (sample z) (sample (γ i)) (β i) →
    Seen O e (α i) (β i) (sample z)) _ (lastWordPC v).succ
  apply check_imp _ (seenPC (kon _) (u.ap ident.left) (v.ap ident.left) ident.right)
  cases f
  · exact cellPC a b (v.ap ident.left) (w.ap ident.left) ident.right
  exact cellPC a b (v.ap ident.left) ident.right (w.ap ident.left)

theorem compact_projection (f : Bool) (R T O Y : Real M) (e j : N M) :
    (∃ n, Pass f R T O e j n Y) ↔
    (∀ X, (∀ n, link f R T X Y n) → LevelOpen O e j X) := by
  constructor
  · rintro ⟨n,h⟩ X v
    exact (seen_iff _ _ _ _).mpr ⟨n,h X (v n)⟩
  intro h
  let P := fun n X => link f R T X Y n → Seen O e j n X
  have d : ChoiceDef M P := fun i x =>
    (linkD f (RV.const _) (RV.const _) x (RV.const _) i).imp
      (seenD O (Num.const _) (Num.const _) i x)
  have l (n) : Local n (P n) := fun X Z a q v =>
    seenL _ _ _ _ X Z a (q ((link_local f a (fun _ _ => rfl)).mpr v))
  apply RR.Internal.bounded_stage d l (fun _ _ b _ u v => seen_mono b (u (link_down b v)))
  intro X
  by_cases v : ∀ n, link f R T X Y n
  · obtain ⟨n,w⟩ := (seen_iff _ _ _ _).mp (h X v)
    exact ⟨n,fun _ => w⟩
  obtain ⟨n,r⟩ := Classical.not_forall.mp v
  exact ⟨n,fun w => (r w).elim⟩

def emit (f : Bool) (R T O : Real M) (e : N M) (shift : N M → N M) (i : N M) :=
  if Pass f R T O e (shift (lo i)) (lo (hi i)) (sample (hi i)) then cp 1 (hi i) else 0

theorem emitPC (f : Bool) (a : TLe R O) (b : TLe T O) (e : N M) (u : Computes (bit O) α) :
    Computes (bit O) (emit f R T O e α) :=
  (passPC f a b e (u.ap ident.left) ident.right.left ident.right).choose
    ((kon 1).pair ident.right) (kon 0)

variable {f₀ : Bool}

theorem emit_mark (v : Enumerates (emit f₀ R T O e α) U) (j w : N M) :
    Mark U j w ↔ Pass f₀ R T O e (α j) (lo w) (sample w) := by
  rw [v]
  simp only [emit,hi_cp,lo_cp]
  constructor
  · rintro ⟨t,h⟩
    split at h
    · rwa [← (cp_inj h).2]
    exact (tagged_ne _ h).elim
  exact fun d => ⟨w,ite_eq_left d⟩

theorem emit_stage (v : Enumerates (emit f₀ R T O e α) U) (j n : N M) (Y : Real M) :
    stage U j n Y ↔ Pass f₀ R T O e (α j) n Y := by
  constructor
  · rintro ⟨w,l,m,c⟩
    exact pass_mono l (passL _ _ _ _ _ _ _ _ Y ((sample_mem w).same c) ((emit_mark v _ _).mp m))
  intro h
  refine ⟨Cyl Y n,by rw [Cyl,lo_tab];exact refl _,(emit_mark v _ _).mpr ?_,own _ _⟩
  rw [Cyl,lo_tab]
  exact passL _ _ _ _ _ _ _ Y _ (agreeCyl (sample_mem (Cyl Y n))) h

theorem emit_open (v : Enumerates (emit f₀ R T O e α) U) (j : N M) (Y : Real M) :
    OpenAt U j Y ↔ (∀ X, (∀ n, link f₀ R T X Y n) → LevelOpen O e (α j) X) := by
  rw [covered,← compact_projection]
  exact exists_congr (fun n => emit_stage v j n Y)

theorem emit_charge (v : Enumerates (emit true R T O e α) U) (j n : N M) :
    quad (charge U j n) ≤ five (size (Seen O e (α j) n) n) :=
  image_charge (seenR _ _ _ _) (stageR _ _ _) n R T (fun X Y h => (emit_stage v j n Y).mp h X)

theorem emit_budget (v : Enumerates (emit true R T O e S) U) (p : Test O e) : Budget U := by
  intro j n
  have l := coarse_charge (seenR O e (S j) n) (stageR U j n) n R T
    (fun X Y h => (emit_stage v j n Y).mp h X)
  have k := stretch_mono (S j) l
  rw [stretch_add,← stretch_s] at k
  exact ll k (p _ _)

theorem random_preimage (a : TLe R O) (b : TLe T O) (p : MartinLof O Y) :
    ∃ X, Graph R T X Y ∧ MartinLof O X := by
  apply Classical.byContradiction
  intro bad
  -- A single effective open covers all nonrandom members of the fiber at every level.
  have u : ∃ e, Test O e ∧ ∀ j X, ¬ MartinLof O X → LevelOpen O e j X := by
    obtain ⟨W,_,c,w,b,_,_,_,_,_,r,_⟩ := universal_test O
    obtain ⟨i,t,l⟩ := compile_test c w b
    exact ⟨i,t,fun j X a => (l j X).mpr (not_not.mp (mt (r X).mpr a) j)⟩
  obtain ⟨e,t,h⟩ := u
  have c := emitPC true a b e (ident.succ)
  obtain ⟨U,v⟩ := represents c.1
  obtain ⟨j,z⟩ := p _ _ c v (emit_budget v t)
  exact z ((emit_open v j Y).mpr (fun X g => h _ X (fun r => bad ⟨X,g,r⟩)))

end FirstJump.Scalar.Internal
