import TableWord824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000
open IU16410
namespace Brief824.Table
open Indexed Syntax Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M) {W : M.obj} {q t : Program M}

def address (M : Sets.{u}) (a l o r y n : M.obj) :=
  ∃ i j k, idx M l i a ∧ idx M o j i ∧ idx M r k j ∧ idx M y n k

def named (W a : M.obj) (q : Program M) :=
  ∃ o r y n, address M a q.len o r y n ∧ names M W q.len o q.op ∧
    names M W q.len r q.reg ∧ names M W q.len y q.yes ∧ names M W q.len n q.no

theorem good {a : M.obj} (e : named W a q) : program q := by
  obtain ⟨_,_,_,_,⟨_,_,_,t',_⟩,a,b,c,d⟩ := e
  exact ⟨t'.1,a.1,b.1,c.1,d.1⟩

include h
theorem enumeration (w : works M W) (p : program q) : ∃ a : O M, named W a.val q := by
  obtain ⟨o,no,fo⟩ := assign h w p.1 p.2.1
  obtain ⟨r,nr,fr⟩ := assign h w p.1 p.2.2.1
  obtain ⟨y,ny,fy⟩ := assign h w p.1 p.2.2.2.1
  obtain ⟨n,nn,fn'⟩ := assign h w p.1 p.2.2.2.2
  obtain ⟨k,u⟩ := Address.index_total h ny nn
  obtain ⟨j,v⟩ := Address.index_total h nr u.2.2.1
  obtain ⟨i,x⟩ := Address.index_total h no v.2.2.1
  obtain ⟨a,s⟩ := Address.index_total h p.1 x.2.2.1
  exact ⟨⟨a,s.2.2.1⟩,o,r,y,n,⟨i,j,k,s,x,v,u⟩,fo,fr,fy,fn'⟩

theorem rigid {a : M.obj} (e : named W a q) (f : named W a t) : q = t := by
  cases q
  cases t
  obtain ⟨o,r,y,n,⟨i,j,k,u,v,x,s⟩,fo,fr,fy,fn'⟩ := e
  obtain ⟨o',r',y',n',⟨i',j',k',u',v',x',s'⟩,go,gr,gy,gn⟩ := f
  simp only at u u' fo fr fy fn' go gr gy gn
  obtain ⟨rfl,rfl⟩ := Address.unique h u u'
  obtain ⟨rfl,rfl⟩ := Address.unique h v v'
  obtain ⟨rfl,rfl⟩ := Address.unique h x x'
  obtain ⟨rfl,rfl⟩ := Address.unique h s s'
  rw [unique h u.1 fo go,unique h u.1 fr gr,unique h u.1 fy gy,unique h u.1 fn' gn]

def addr (w a l o r y n : Nat) :=
  someQ (someQ (someQ (both (Syntax.index (w+3) (l+3) 2 (a+3))
    (both (Syntax.index (w+3) (o+3) 1 2)
      (both (Syntax.index (w+3) (r+3) 0 1) (Syntax.index (w+3) (y+3) (n+3) 0))))))

theorem addr_ok (s : Nat → M.obj) (w a l o r y n : Nat) (hw : s w = M.omega) :
    (addr w a l o r y n).holds M.mem s ↔ address M (s a) (s l) (s o) (s r) (s y) (s n) := by
  simp only [addr,address,some_ok,both_ok]
  refine exists_congr fun i => exists_congr fun j => exists_congr fun k => ?_
  let t := push k (push j (push i s))
  rw [index_ok h t (w+3) _ _ _ hw,index_ok h t (w+3) _ _ _ hw,
    index_ok h t (w+3) _ _ _ hw,index_ok h t (w+3) _ _ _ hw]
  rfl

def nameF (w W a l op reg yes no : Nat) :=
  someQ (someQ (someQ (someQ (both (addr (w+4) (a+4) (l+4) 3 2 1 0)
    (both (form (w+4) (W+4) (l+4) 3 (op+4))
    (both (form (w+4) (W+4) (l+4) 2 (reg+4))
    (both (form (w+4) (W+4) (l+4) 1 (yes+4)) (form (w+4) (W+4) (l+4) 0 (no+4)))))))))

theorem name_ok (s : Nat → M.obj) (w W a l op reg yes no : Nat) (hw : s w = M.omega) :
    (nameF w W a l op reg yes no).holds M.mem s ↔
      named (s W) (s a) (Run.F.prog (M := M) s l op reg yes no) := by
  simp only [nameF,named,some_ok,both_ok]
  refine exists_congr fun o => exists_congr fun r => exists_congr fun y =>
    exists_congr fun n => ?_
  let t := push n (push y (push r (push o s)))
  rw [addr_ok h t (w+4) _ _ _ _ _ _ hw,form_ok h t (w+4) _ _ _ _ hw,
    form_ok h t (w+4) _ _ _ _ hw,form_ok h t (w+4) _ _ _ _ hw,form_ok h t (w+4) _ _ _ _ hw]
  rfl
end Brief824.Table
