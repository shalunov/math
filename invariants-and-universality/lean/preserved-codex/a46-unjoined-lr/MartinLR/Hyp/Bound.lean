import MartinLR.Hyp.Tree
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Hyp
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {s f : Fn M} {x y b g r : Real M} {n m i j k e t u v w : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}

variable {T : N M → Prop}
def addr (w : N M) := S (S (S w))
def decode (i : N M) := pred (pred (pred i))
@[simp] theorem decode_addr (w : N M) : decode (addr w) = w := by simp [decode,addr]

/-- Put zero first, then all tree addresses, then the unused addresses
in numerical order. Rows 1 and 2 are available above the entire tree. -/
def layer (T : N M → Prop) (i : N M) : N M :=
  if i = 0 then 0 else if addr (decode i) = i ∧ T (decode i) then 1 else S 1

def block (k i j : N M) := if k = 1 then KB (decode i) (decode j) else i < j
def Before (T : N M → Prop) (i j : N M) :=
  layer T i < layer T j ∨ layer T i = layer T j ∧ block (layer T i) i j
def bound (T : N M → Prop) := relation (Before T)

theorem layerD (d : LocalPred M T) (a : Num A I) :
    Num A (fun z => layer T (I z)) :=
  let b := a.pred.pred.pred
  Num.cond (a.eq (Num.const 0)) (Num.const _)
    (Num.cond ((b.s.s.s.eq a).and (d b)) (Num.const _) (Num.const _))

theorem beforeD (d : LocalPred M T) : RelD M (Before T) := by
  intro Γ A I J a b
  let p := layerD (T:=T) d a
  let q := layerD (T:=T) d b
  apply D.or (p.lt q); apply D.and (p.eq q)
  let r := p.eq (Num.const 1)
  apply ((r.imp (kbD a.pred.pred.pred b.pred.pred.pred)).and (r.neg.imp (a.lt b))).congr
  intro z
  by_cases e : layer T (I z) = 1 <;> simp [block,e,decode]

theorem layer_tree (t : T w) : layer T (addr w) = 1 := by
  rw [layer,ite_eq_right (show addr w ≠ 0 from sn _),decode_addr,ite_eq_left ⟨rfl,t⟩]

theorem layer_one (h : layer T i = 1) : addr (decode i) = i ∧ T (decode i) := by
  unfold layer at h
  split at h
  · exact (nz h.symm).elim
  split at h
  · assumption
  exact (ne_of_lt (next _) h.symm).elim

theorem layer_zero (T : N M → Prop) : layer T 0 = 0 := by simp [layer]
theorem layer_first (T : N M → Prop) : layer T 1 = S 1 := by
  have a : addr (decode (1 : N M)) ≠ 1 := fun e => sn _ (injS e)
  simp [layer,nz,a]

theorem block_trans (a : block k i j) (b : block k j n) : block k i n := by
  by_cases e : k = 1
  · simp only [block,e,ite_true] at *
    exact kb_trans a b
  simp only [block,e,ite_false] at *
  exact trans a b

theorem before_linear (d : LocalPred M T) : Linear (bound T) := by
  have a := @beforeD _ T d
  have l (i j) : Lt (bound T) i j ↔ Before T i j := rel_lt (P:=Before T) a i j
  refine ⟨fun i j _ => ⟨rel_dom (P:=Before T) a i,rel_dom (P:=Before T) a j⟩,?_,?_,?_⟩
  · intro i h
    rcases (l i i).mp h with p|⟨_,p⟩
    · exact ir _ p
    unfold block at p
    split at p
    · exact kb_ir _ p
    exact ir _ p
  · intro i j k u v
    rw [l] at u v ⊢
    rcases u with u|⟨e,u⟩ <;> rcases v with v|⟨f,v⟩
    · exact .inl (trans u v)
    · exact .inl (by rw [← f];exact u)
    · exact .inl (by rw [e];exact v)
    rw [← e] at v
    exact .inr ⟨e.trans f,block_trans u v⟩
  intro i j _ _ ne
  rw [l,l]
  rcases total (layer T i) (layer T j) with (e|p)|p
  · suffices h : block (layer T i) i j ∨ block (layer T i) j i from
      h.imp (fun h => .inr ⟨e,h⟩) (fun h => .inr ⟨e.symm,by rw [← e]; exact h⟩)
    by_cases p : layer T i = 1
    · simp only [block,p,ite_true]
      apply kb_total
      intro v
      exact ne ((layer_one p).1.symm.trans ((congrArg addr v).trans (layer_one (e.symm.trans p)).1))
    simp only [block,p,ite_false]
    rcases total i j with (g|t)|t
    · exact (ne g).elim
    · exact .inl t
    exact .inr t
  · exact .inl (.inl p)
  exact .inr (.inl p)

theorem bound_full (d : LocalPred M T) (wf : NoPath T) : Full (bound T) := by
  have a := @beforeD _ T d
  have dom (i) : Dom (bound T) i := rel_dom (P:=Before T) a i
  have l (i j) : Lt (bound T) i j ↔ Before T i j := rel_lt (P:=Before T) a i j
  refine ⟨⟨before_linear (T:=T) d,?_⟩,dom,?_⟩
  · rintro r ⟨x,_,p⟩
    let P := fun k => ∃ i, bit r i = 1 ∧ layer T i = k
    have h : LocalPred M P := by
      intro Γ A I k
      apply D.exN
      let i := Num.norm (V.last A)
      exact ((bitD (RV.const r) i).eq (Num.const _)).and ((layerD (T:=T) d i).eq k.up)
    let k := minim P
    have m := min_spec (P:=P) h ⟨_,x,p,rfl⟩
    let Q := fun i => bit r i = 1 ∧ layer T i = k
    have e : LocalPred M Q := fun i => ((bitD (RV.const r) i).eq (Num.const _)).and
      ((layerD (T:=T) d i).eq (Num.const _))
    suffices b : ∃ i, Q i ∧ ∀ j, Q j → ¬block k j i by
      obtain ⟨i,⟨u,v⟩,c⟩ := b
      refine ⟨i,dom i,u,fun j t q => ?_⟩
      have g := (l j i).mp t
      unfold Before at g
      rw [v] at g
      rcases g with g|⟨g,b⟩
      · exact m.2 _ g ⟨j,q,rfl⟩
      rw [g] at b
      exact c _ ⟨q,g⟩ b
    by_cases z : k = 1
    · let R := fun w => Q (addr w)
      have sub {j} (q : Q j) := layer_one (q.2.trans z)
      obtain ⟨j,b⟩ := m.1
      have eq := (sub b).1
      obtain ⟨w,q,u⟩ := kb_min (P:=R) wf (fun i => e i.s.s.s)
        (fun i p => by simpa only [decode_addr] using (sub p).2) ⟨decode j,by unfold R; rw [eq];exact b⟩
      refine ⟨addr w,q,fun j v t => ?_⟩
      simp only [block,z,ite_true,decode_addr] at t
      exact u (decode j) (by unfold R;rw [(sub v).1];exact v) t
    have t := min_spec (P:=Q) e m.1
    exact ⟨_,t.1,fun j v b => t.2 j (by simpa only [block,z,ite_false] using b) v⟩
  intro i t
  have e := (l i 0).mp t
  unfold Before at e
  rw [layer_zero] at e
  rcases e with e|⟨e,p⟩
  · exact lt0 _ e
  simp only [block,e,Ne.symm nz,ite_false] at p
  exact lt0 _ p

theorem earlier (d : LocalPred M T) (a : T w) (b : T (extend w i)) :
    Lt (bound T) (addr (extend w i)) (addr w) := by
  apply (rel_lt (P:=Before T) (@beforeD _ T d) _ _).mpr
  simp only [Before,layer_tree a,layer_tree b,block,ite_true,decode_addr]
  exact .inr ⟨trivial,kb_ext _ _⟩

end MartinLR.Hyp
