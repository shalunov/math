import YuNativeScope

/-! All levels of one universal relative test. Registration at level zero
is exactly the predicate used for the CE masks and the jump mass name. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8114.Oracle
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j : Γ → N M} {x : Γ → Real M}
variable {X W : Real M} {a b c : Fn M}

def Fits (X : Real M) (j e n : N M) :=
  stretch (size (Seen X e (plus j (S e)) n) n) (S (plus j (S e))) ≤ pow n

theorem fitsPC (p : Computes (bit X) a) (u : Computes (bit X) b) (v : Computes (bit X) c) :
    Check (bit X) (fun i => Fits X (a i) (b i) (c i)) := by
  have g := p.add u.succ
  have d : Computes (bit X) (fun i => size (Seen X (b i) (plus (a i) (S (b i))) (c i)) (c i)) := by
    apply countLevelPC (T:=fun i => slice (Seen X (b i) (plus (a i) (S (b i))) (c i)) (c i))
      _ v (fun _ _ ⟨r,h,_⟩ => ⟨r,h⟩)
    exact ((levelPC (v.ap ident.left) ident.right).both
      (seenPC (u.ap ident.left) (g.ap ident.left) (v.ap ident.left) ident.right)).congr
        fun _ => (slice_iff (seenL _ _ _ _) _).symm
  exact Check.le (shiftPC d g.succ) (shiftPC (kon 1) v)

theorem fitsD (X : Real M) (l : N M) (u : Num A i) (v : Num A j) :
    D A (fun z => Fits X l (i z) (j z)) := by
  simpa only [lo_cp,hi_cp] using
    (fitsPC (X:=X) (kon l) ident.left ident.right).localPred (u.cp v)

def Register (X : Real M) (j w : N M) :=
  ∃ e, e < lo w ∧ Fits X j e (lo w) ∧ Seen X e (plus j (S e)) (lo w) (sample w)

theorem build (X : Real M) :
    ∃ W, TLe W X ∧ ∀ j w, Mark W j w ↔ Register X j w := by
  have p : Check (bit X) (fun i => Register X (lo i) (hi i)) := by
    apply checkSome (T:=fun i e => Fits X (lo i) e (lo (hi i)) ∧
      Seen X e (plus (lo i) (S e)) (lo (hi i)) (sample (hi i))) _ ident.right.left
    exact (fitsPC ident.left.left ident.right ident.left.right.left).both
      (seenPC ident.right (ident.left.left.add ident.right.succ) ident.left.right.left
        ident.left.right)
  obtain ⟨W,u,v⟩ := check_real p
  exact ⟨W,u,fun j w => (v (cp j w)).trans (by rw [lo_cp,hi_cp])⟩

def SliceAt (X : Real M) (j e n : N M) (r : Real M) :=
  ∃ m, m ≤ n ∧ Fits X j e m ∧ Seen X e (plus j (S e)) m r

theorem sliceAtD (X : Real M) (l n : N M) (u : Num A i) (v : RV A x) :
    D A (fun z => SliceAt X l (i z) n (x z)) := by
  apply D.exN
  let m := Num.norm (V.last A)
  exact (m.le (Num.const _)).and ((fitsD X l u.up m).and
    (seenD X u.up ((Num.const l).add u.up.s) m v.up))

theorem paid (X : Real M) (j e n : N M) :
    stretch (size (SliceAt X j e n) n) (plus (S j) (S e)) ≤ pow n := by
  rw [sp]
  let P (i : N M) := ∃ m, i ≤ m ∧ m ≤ n ∧ Fits X j e m
  have d : LocalPred M P := by
    intro Γ A i p
    apply D.exN
    let m := Num.norm (V.last A)
    exact (p.up.le m).and ((m.le (Num.const _)).and (fitsD X j (Num.const _) m))
  by_cases b : P 0
  · obtain ⟨_,⟨m,a,l,h⟩,c⟩ := max_index d b
      ⟨S n,fun i ⟨_,u,v,_⟩ => ltS.mpr (ll u v)⟩
    have s : ∀ r, SliceAt X j e n r → Seen X e (plus j (S e)) m r := by
      rintro r ⟨t,u,v,z⟩
      exact seen_mono ((total _ _).resolve_right
        (fun y => c ⟨t,Sle.mpr (llt a y),u,v⟩)) z
    have p : Region M (SliceAt X j e n) := fun v => sliceAtD X j n (Num.const _) v
    apply ll (stretch_mono _ (size_mono p (seenR _ _ _ _) n s))
    obtain ⟨t,rfl⟩ := apart l
    rw [size_scale (seenR _ _ _ _) (seenL _ _ _ _),stretch_swap,pow,stretch_assoc]
    exact stretch_mono t h
  have z : size (SliceAt X j e n) n = 0 :=
    (Card.zero (P:=slice (SliceAt X j e n) n)
      (fun _ ⟨_,_,m,l,h,_⟩ => b ⟨m,zle _,l,h⟩)).value
  rw [z,zero_stretch]
  exact zle _

theorem all_bounds (h : ∀ j w, Mark W j w ↔ Register X j w) : Budget W := by
  intro j n
  let F := fun i => slice (SliceAt X j i n) n
  have d : SeqDef M F := by
    intro Γ A i k u w
    apply D.exR
    let r := RV.view (V.last A)
    exact (w.up.eq (cylD r (Num.const _))).and (sliceAtD X j n u.up r)
  have sub : ∀ v, Hit W j n v → Rows F n v := by
    rintro _ ⟨r,rfl,w,l,b,t⟩
    obtain ⟨e,q,p,z⟩ := (h _ _).mp b
    exact ⟨e,tll q l,r,rfl,lo w,l,p,seenL _ _ _ _ _ _ ((sample_mem w).same t) z⟩
  have w : ∀ i v, F i v → Level n v := fun _ _ ⟨r,e,_⟩ => ⟨r,e⟩
  exact ll (stretch_mono _ ((hit_count W j n).subset (rows_card d w n) sub))
    (geom_sum d w (fun i => paid X j i n) n)

theorem includes (h : ∀ j w, Mark W j w ↔ Register X j w)
    {e : N M} (t : Test X e) (j : N M) (r : Real M) :
    LevelOpen X e (plus j (S e)) r → OpenAt W j r := by
  intro a
  obtain ⟨n,v⟩ := (seen_iff _ _ _ _).mp a
  let k := plus n (S e)
  refine ⟨Cyl r k,(h _ _).mpr ⟨e,?_,?_,?_⟩,own _ _⟩
  · rw [Cyl,lo_tab]; exact tll (next _) (leQ _ _)
  · exact t _ _
  rw [Cyl,lo_tab]
  exact seenL _ _ _ _ r _ (agreeCyl (sample_mem (Cyl r k))) (seen_mono (leP _ _) v)

theorem universal_test (X : Real M) :
    ∃ W : Real M, TLe W X ∧ Computes (bit X) (emitAll W) ∧ Enumerates (emitAll W) W ∧
      Budget W ∧ Bank X W ∧ CE X W ∧ Named (jump X) W ∧ Cap W 1 1 ∧
      (∀ (p : Fn M) (V : Real M), Computes (bit X) p → Enumerates p V → Budget V →
        ∃ k, ∀ j r, OpenAt V (plus j k) r → OpenAt W j r) ∧
      (∀ r, MartinLof X r ↔ ¬AllOpen W r) ∧
      ∀ r, ¬OpenAt W 0 r → MartinLof X r := by
  obtain ⟨W,t,h⟩ := build X
  have b : Bank X W := fun w => (h 0 w).trans (by
    simp only [Register,Fits,zp,Kept,Affordable,population])
  have c := CE_bank t b
  have z := all_bounds h
  refine ⟨W,t,emitAllPC t,registers W,z,b,c,jump_names c,half b,?_,?_,
    fun r v => native_random (avoided b v)⟩
  · intro p V a m u
    obtain ⟨e,q,l⟩ := compile_test a m u
    exact ⟨S e,fun j r v => includes h q j r ((l _ _).mpr v)⟩
  intro r
  constructor
  · intro g s
    obtain ⟨j,u⟩ := g _ _ (emitAllPC t) (registers W) z
    exact u (s j)
  intro g
  apply native_random
  intro e u
  obtain ⟨j,p⟩ := Classical.not_forall.mp g
  exact ⟨_,fun v => p (includes h u j r v)⟩

end IU8114.Oracle
