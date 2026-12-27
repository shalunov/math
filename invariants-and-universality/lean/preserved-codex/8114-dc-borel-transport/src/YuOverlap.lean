import YuBank

open IU16410 IU823FO IU821FO IU8111 IU8111DC
noncomputable section
namespace IU8114.Transport
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M} {B : Basis C}
variable {P Q : M.obj → Prop} {x y : M.obj → Real M}
variable {i j : Γ → N M} {a : Γ → M.obj}

variable {r s : Γ → Real M} {U V : Real M} {k n : N M}
def Both (U V : Real M) (n : N M) (r : Real M) := stage U 0 n r ∧ stage V 0 n r
def Band (U V : Real M) (k : N M) := ∀ n, stretch (size (Both U V n) n) k ≤ pow n

theorem bothR (U V : Real M) (n : N M) : Region M (Both U V n) :=
  fun u => (stageR U 0 n u).and (stageR V 0 n u)
theorem bandD (u : RV A r) (v : RV A s) (a : Num A i) :
    D A (fun z => Band (r z) (s z) (i z)) := by
  apply D.allN
  let n := Num.norm (IU823FO.V.last A)
  have h : Num A.up (fun z => size (Both (r z.1) (s z.1) (asN M z.2)) (asN M z.2)) := by
    apply countD (P:=fun z : Γ × M.obj => slice (Both (r z.1) (s z.1) (asN M z.2)) (asN M z.2))
    apply D.exR
    let w := (Num.norm (IU823FO.V.last A.up)).up
    let y := RV.view (IU823FO.V.last A.up.up)
    exact (w.eq (cylD y n.up.up)).and ((stageD u.up.up.up (Num.const _) n.up.up y).and
      (stageD v.up.up.up (Num.const _) n.up.up y))
  exact (stretchD h a.up).le (stretchD (Num.const _) n)

theorem Band.flip (h : Band U V k) : Band V U k := by
  intro n
  rw [show Both V U n = Both U V n from funext fun _ => propext and_comm]
  exact h n

theorem near_tail_cost {m : N M} (h : Near U k m) (n : N M) :
    stretch (size (Tail U 0 m n) n) k ≤ pow n := by
  obtain ⟨a,e,d⟩ := h
  rcases total m n with b|b
  · exact digit_tail e d b
  have z : size (Tail U 0 m n) n = 0 :=
    (Card.zero (P:=slice (Tail U 0 m n) n)
      (fun _ ⟨r,_,t,y⟩ => y (stage_mono (le_of_lt b) r t))).value
  rw [z,zero_stretch]; exact zle _

def Leak (F G : N M → Real M) (n : N M) (r : Real M) :=
  ∃ i, i < n ∧ Both (F i) (G i) n r

theorem band_sum {F G : N M → Real M} (p : ListIn F) (q : ListIn G)
    (h : ∀ i, Band (F i) (G i) (plus (S k) (S i))) {A B : Real M} {m : N M}
    (b : Near A (S k) m)
    (s : ∀ n r, Both A B n r → Tail A 0 m n r ∨ Leak F G n r) : Band A B k := by
  intro n
  let T := fun i => slice (Both (F i) (G i) n) n
  have td : SeqDef M T := by
    intro Γ C _ _ i w
    apply D.exR
    let r := RV.view (IU823FO.V.last C)
    exact (w.up.eq (cylD r (Num.const _))).and
      ((stageD (p i.up) (Num.const _) (Num.const _) r).and
       (stageD (q i.up) (Num.const _) (Num.const _) r))
  have sub : ∀ i w, T i w → Level n w := fun _ _ ⟨r,v,_⟩ => ⟨r,v⟩
  have u := geom_sum (k:=S k) td sub (fun i => h i n) n
  have l : size (Both A B n) n ≤ plus (size (Tail A 0 m n) n) (count (Rows T n)) := by
    apply union_count (size_card (bothR _ _ _) _) (size_card (tailR _ _ _ _) _)
      (rows_card td sub n) (slice_local (tailR _ _ _ _) _) (fun w => td.rows (Num.const _) w)
    rintro _ ⟨r,rfl,v⟩
    rcases s n r v with a|⟨i,c,z⟩
    · exact .inl ⟨_,rfl,a⟩
    exact .inr ⟨_,c,_,rfl,z⟩
  apply ll (stretch_mono k l)
  rw [stretch_add]
  have v := near_tail_cost b n
  rw [stretch_s] at u v
  have e := sum_mono v u
  rw [add_swap] at e
  exact cancel_stretch (n:=1) (by
    rw [show (1:N M) = S 0 from rfl,stretch_s,stretch_s,stretch_zero,stretch_zero]
    exact e)

theorem gap_of_heavy (b : Band U V k) (l : ¬Cap U k 1) :
    ∃ d a, a < pow d ∧ Cap V d a := by
  obtain ⟨m,g⟩ := Classical.not_forall.mp l
  have heavy : pow m < stretch (charge U 0 m) k := not_not.mp
    (fun a => g ((total _ _).resolve_right a))
  let t := plus m k
  have pos : 0 < pow t := pow_pos _
  have low : pred (pow t) < pow t := by
    rcases casesN (pow t) with e|⟨j,e⟩
    · rw [e] at pos; exact (ir _ pos).elim
    rw [e,pred_s]; exact next _
  refine ⟨t,pred (pow t),low,fun n => ?_⟩
  let w := plus m n
  have scale : stretch (charge U 0 m) n ≤ charge U 0 w := by
    change stretch (size (stage U 0 m) m) n ≤ size (stage U 0 w) w
    rw [← size_scale (stageR _ _ _) (stageL _ _ _)]
    exact size_mono (stageR _ _ _) (stageR _ _ _) _ (stage_mono (leP _ _))
  have heavy' : plus (pow w) (pow n) ≤ stretch (charge U 0 w) k := by
    have z := ll (stretch_mono n (Sle.mpr heavy)) (show stretch (stretch (charge U 0 m) k) n ≤ stretch (charge U 0 w) k by
      rw [stretch_swap]; exact stretch_mono k scale)
    rw [show S (pow m) = plus (pow m) 1 by rw [show (1 : N M) = S 0 from rfl,ps,p0],
      stretch_add] at z
    rw [show pow w = stretch (pow m) n from stretch_assoc 1 m n]
    exact z
  let L := fun r => stage U 0 w r ∧ ¬ stage V 0 w r
  have lr : Region M L := fun x => (stageR U 0 w x).and (stageR V 0 w x).neg
  have a : charge U 0 w = plus (size (Both U V w) w) (size L w) := by
    apply size_add (T:=stage U 0 w) (bothR _ _ _) lr
      (fun _ _ h v => ⟨stageL _ _ _ _ _ h v.1,stageL _ _ _ _ _ h v.2⟩)
      (fun _ a b => b.2 a.2)
    exact fun r => ⟨fun v => (em _).elim (fun o => .inl ⟨v,o⟩) (fun o => .inr ⟨v,o⟩),
      fun p => p.elim And.left And.left⟩
  rw [a,stretch_add] at heavy'
  have h : pow n ≤ stretch (size L w) k := drop_add (ll (monoL _ (b w)) heavy')
  have c : plus (charge V 0 w) (size L w) ≤ pow w := by
    let T := fun r => stage V 0 w r ∨ L r
    have r : Region M T := fun v => (stageR _ _ _ v).or (lr v)
    have v := size_add (T:=T) (stageR V 0 w) lr (stageL _ _ _) (fun _ a b => b.2 a)
      (fun _ => Iff.rfl)
    exact v ▸ size_le r w
  have a' : stretch (charge V 0 n) m ≤ charge V 0 w := by
    change stretch (size (stage V 0 n) n) m ≤ size (stage V 0 w) w
    rw [← size_scale (stageR _ _ _) (stageL _ _ _),comm n m]
    exact size_mono (stageR _ _ _) (stageR _ _ _) _ (stage_mono (leQ _ _))
  have e := ll (sum_mono (stretch_mono k a') h) (show plus (stretch (charge V 0 w) k) (stretch (size L w) k) ≤ stretch (pow w) k by
    rw [← stretch_add]; exact stretch_mono k c)
  rw [← stretch_assoc,show stretch (pow w) k = stretch (pow t) n from by
    rw [show pow w = stretch (pow m) n from stretch_assoc _ _ _,
      show pow t = stretch (pow m) k from stretch_assoc _ _ _,stretch_swap]] at e
  have id : pow t = plus (pred (pow t)) 1 := by
    rcases casesN (pow t) with g|⟨j,g⟩
    · rw [g] at pos; exact (ir _ pos).elim
    rw [g,pred_s,show (1:N M) = S 0 from rfl,ps,p0]
  rw [id,stretch_add,comm _ (pow n),comm _ (stretch 1 n)] at e
  exact drop_add e

end IU8114.Transport
