import MartinLR.Hyp.Bridge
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

variable {o a b' : Real M} {p q : Fn M}

def ProductLt (p q : Fn M) (o : Real M) (B : N M → Real M) (i j : N M) :=
  Lt o (p i) (p j) ∨ p i = p j ∧ Lt (B (p i)) (q i) (q j)

theorem product_full {B : N M → Real M}
    (a : Inside p) (b : Inside q) (inj : ∀ i j, p i = p j → q i = q j → i = j)
    (u : p 0 = 0) (v : q 0 = 0) (h : Full o) (g : ∀ i, Full (B i))
    (d : RelD M (ProductLt p q o B)) :
    Full (relation (ProductLt p q o B)) := by
  let A := relation (ProductLt p q o B)
  have l (i j) : Lt A i j ↔ ProductLt p q o B i j := rel_lt (P:=ProductLt p q o B) d i j
  have dom (i) : Dom A i := rel_dom (P:=ProductLt p q o B) d _
  refine ⟨⟨⟨fun i j _ => ⟨dom _,dom _⟩,?_,?_,?_⟩,?_⟩,dom,?_⟩
  · intro i t
    exact ((l _ _).mp t).elim (h.1.1.2.1 _) (fun z => (g _).1.1.2.1 _ z.2)
  · intro i j k s t
    rw [l] at s t ⊢
    rcases s with s|⟨e,s⟩ <;> rcases t with t|⟨f,t⟩
    · exact .inl (h.1.1.2.2.1 _ _ _ s t)
    · exact .inl (by rw [← f];exact s)
    · exact .inl (by rw [e];exact t)
    rw [← e] at t
    exact .inr ⟨e.trans f,(g _).1.1.2.2.1 _ _ _ s t⟩
  · intro i j _ _ ne
    rw [l,l]
    by_cases e : p i = p j
    · have c := g (p i)
      exact (c.1.1.2.2.2 _ _ (c.2.1 (q i)) (c.2.1 (q j)) (fun w => ne (inj _ _ e w))).imp
        (fun w => .inr ⟨e,w⟩) (fun w => .inr ⟨e.symm,by rw [← e];exact w⟩)
    exact (h.1.1.2.2.2 _ _ (h.2.1 _) (h.2.1 _) e).imp Or.inl Or.inl
  · rintro r ⟨x,_,w⟩
    let P := fun k => ∃ i, bit r i = 1 ∧ p i = k
    have dp : LocalPred M P := by
      intro Γ C I k
      let i := Num.norm (V.last C)
      apply D.exN
      exact ((bitD (RV.const _) i).eq (Num.const _)).and (((FnV.fixed a).call i).eq k.up)
    obtain ⟨k,_,⟨y,t,e⟩,m⟩ := h.1.least (P:=P) dp ⟨p x,h.2.1 _,x,w,rfl⟩
    let Q := fun j => ∃ i, bit r i = 1 ∧ p i = k ∧ q i = j
    have dq : LocalPred M Q := by
      intro Γ C I j
      let i := Num.norm (V.last C)
      apply D.exN
      exact ((bitD (RV.const _) i).eq (Num.const _)).and
        ((((FnV.fixed a).call i).eq (Num.const _)).and (((FnV.fixed b).call i).eq j.up))
    obtain ⟨j,_,⟨i,c,f,w⟩,n⟩ := (g k).1.least (P:=Q) dq ⟨q y,(g k).2.1 _,y,t,e,rfl⟩
    refine ⟨i,dom i,c,fun z t u => ?_⟩
    rw [l,ProductLt,f,w] at t
    rcases t with t|⟨r,t⟩
    · exact m _ t ⟨z,u,rfl⟩
    rw [r] at t
    exact n _ t ⟨z,u,r,rfl⟩
  intro i t
  rw [l,ProductLt,u,v] at t
  exact t.elim (h.2.2 _) (fun z => (g _).2.2 _ z.2)

def natural (M : Model.{u}) := relation (M:=M) (· < ·)
theorem natLt (i j : N M) : Lt (natural M) i j ↔ i < j :=
  rel_lt (P:=(· < ·)) (fun i j => i.lt j) i j
theorem natFull (M : Model.{u}) : Full (natural M) := by
  have d (i : N M) : Dom (natural M) i := rel_dom (P:=(· < ·)) (fun i j => i.lt j) _
  refine ⟨⟨⟨fun i j _ => ⟨d i,d j⟩,fun i l => ir i ((natLt _ _).mp l),
    fun _ _ _ a b => (natLt _ _).mpr (trans ((natLt _ _).mp a) ((natLt _ _).mp b)),?_⟩,?_⟩,
    d,fun _ l => lt0 _ ((natLt _ _).mp l)⟩
  · intro i j _ _ e
    rw [natLt,natLt]
    rcases total i j with (t|t)|t
    · exact (e t).elim
    · exact .inl t
    exact .inr t
  rintro r ⟨i,_,w⟩
  have h := min_spec (P:=fun j => bit r j = 1) (fun i => (bitD (RV.const _) i).eq (Num.const _))
    ⟨i,w⟩
  exact ⟨_,d _,h.1,fun j l => h.2 _ ((natLt _ _).mp l)⟩

def bits (o : Real M) := relation (ProductLt lo hi o (fun _ => natural M))

theorem bitsD (o : Real M) : RelD M (ProductLt lo hi o (fun _ => natural M)) :=
  fun i j => (ltD (RV.const _) i.lo j.lo).or
    ((i.lo.eq j.lo).and (ltD (RV.const _) i.hi j.hi))

theorem bit_order (o : Real M) (i j : N M) :
    Lt (bits o) i j ↔ Lt o (lo i) (lo j) ∨ lo i = lo j ∧ hi i < hi j := by
  rw [bits,rel_lt (P:=ProductLt lo hi o (fun _ => natural M)) (bitsD _),ProductLt,natLt]

theorem bits_full (h : Full o) : Full (bits o) := by
  have u : cp (0 : N M) 0 = 0 := by simp [cp]
  have a : lo (0:N M) = 0 := by simpa only [u] using lo_cp (0:N M) 0
  have b : hi (0:N M) = 0 := by simpa only [u] using hi_cp (0:N M) 0
  apply product_full (Computes.ident (o:=bit o)).left.1 (Computes.ident (o:=bit o)).right.1
    _ a b h (fun _ => natFull M) (bitsD _)
  intro i j e f
  have k := RR.Internal.Listing.Lottery.Shift.full_pair i
  rw [e,f,RR.Internal.Listing.Lottery.Shift.full_pair] at k
  exact k.symm

def side (i : N M) := hi (div2 i)
def rank (i : N M) := lo (div2 i)
def part (a b : Real M) (k : N M) := if k = 0 then a else b
def sumOrd (a b : Real M) := relation (ProductLt side rank (natural M) (part a b))

theorem sumD (a b : Real M) : RelD M (ProductLt side rank (natural M) (part a b)) := by
  intro Γ A I J i j
  let v := (FnV.fixed (compDiv (bit a)).1).call i
  let w := (FnV.fixed (compDiv (bit a)).1).call j
  apply D.or (ltD (RV.const _) v.hi w.hi)
  apply D.and (v.hi.eq w.hi)
  let q := v.hi.eq (Num.const 0)
  apply ((q.imp (ltD (RV.const a) v.lo w.lo)).and
    (q.neg.imp (ltD (RV.const b) v.lo w.lo))).congr
  intro z
  change (_ ∧ _) ↔ Lt (part a b (hi (div2 (I z)))) _ _
  by_cases e : hi (div2 (I z)) = 0 <;> simp [part,e,rank]

theorem sum_order (a b : Real M) (i j : N M) :
    Lt (sumOrd a b) i j ↔ side i < side j ∨
      side i = side j ∧ Lt (part a b (side i)) (rank i) (rank j) := by
  rw [sumOrd,rel_lt (P:=ProductLt side rank (natural M) (part a b)) (sumD _ _),ProductLt,natLt]

theorem sum_full (h : Full a) (g : Full b) : Full (sumOrd a b) := by
  have u : div2 (0 : N M) = cp 0 0 := by simpa only [ev0] using div_even (0:N M)
  apply product_full (compDiv (bit a)).right.1 (compDiv (bit a)).left.1 _
    (show side (0 : N M) = 0 by rw [side,u,hi_cp])
    (show rank (0 : N M) = 0 by rw [rank,u,lo_cp])
    (natFull M) (fun i => by unfold part;split <;> assumption) (sumD a b)
  intro i j e f
  rcases parity i with ⟨i,rfl|rfl⟩ <;> rcases parity j with ⟨j,rfl|rfl⟩ <;>
    simp only [div_even,div_odd,hi_cp,lo_cp] at e f <;> simp [f] <;>
    first | exact (nz e).elim | exact (nz e.symm).elim

theorem ee (a b : Real M) (i j : N M) :
    Lt (sumOrd a b) (ev i) (ev j) ↔ Lt a i j := by
  simp [sum_order,side,rank,div_even,ir,part]
theorem oo (a b : Real M) (i j : N M) :
    Lt (sumOrd a b) (S (ev i)) (S (ev j)) ↔ Lt b i j := by
  simp [sum_order,side,rank,div_odd,ir,part,nz]
theorem eo (a b : Real M) (i j : N M) :
    Lt (sumOrd a b) (ev i) (S (ev j)) := by
  apply (sum_order _ _ _ _).mpr
  left
  simp only [side,div_even,div_odd,hi_cp]
  exact next _


private theorem into_sum {p : Fn M} (h : Full o) (g : Full a) (l : TLe o x)
    (c : Computes (bit x) p) (v : ∀ i j, Lt o i j → Lt a (p i) (p j)) :
    TLe (hierarchy o x) (hierarchy a x) := by
  let R := fun w i => p i = w
  apply transport (R:=R) (δ:=fun k => p (hi k)) (ρ:=p) h.1 g.1 (TLe.refl _) l
    (fun i j => ((FnV.fixed c.1).call j).eq i) (c.ap Computes.ident.right) c
    (fun w i _ => ⟨g.2.1 w,h.2.1 i⟩) _ (fun _ _ => rfl) _ (fun _ _ _ => rfl)
  intro w i j q t
  change p i = w at q
  rw [hi_cp,← q]
  exact ⟨v _ _ t,rfl⟩

theorem sum_right (h : Full a) (g : Full b) (l : TLe b x) :
    TLe (hierarchy b x) (hierarchy (sumOrd a b) x) :=
  into_sum (p:=fun i => S (ev i)) g (sum_full h g) l
    (Computes.ident.add Computes.ident).succ (fun _ _ => (oo _ _ _ _).mpr)

theorem sum_left (h : Full a) (g : Full b) (l : TLe a x) :
    TLe (hierarchy a x) (hierarchy (sumOrd a b) x) :=
  into_sum (p:=ev) h (sum_full h g) l
    (Computes.ident.add Computes.ident) (fun _ _ => (ee _ _ _ _).mpr)

end MartinLR.Hyp
