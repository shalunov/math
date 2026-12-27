import IU881Decode
/-! One prefix reader per internal program row, valid for every
successful execution of the fixed program on the translated oracle. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}

open IU821FO Computes
variable {p c y : Real M} {o G L B F' f' g' h' : Fn M}

open IU823FO.Machine (Row)

def executed (p : Real M) (P : M.obj) (n : N M) (y : Real M) (F : M.obj) :=
  ∀ j, j < n → Row (bit (join p y)) F j (val M P j) (Machine.entry M F j)

def readerAt (p : Real M) (P : M.obj) (n k : N M) :=
  ∃ R, Computes (bit p) (val M R) ∧ ∀ y F, executed p P n y F →
    tracks y (val M R) (Machine.entry M F k)

theorem reader_exists (a : Computes (bit p) G)
    (b : ∀ y F, executed p P n y F → tracks y G (Machine.entry M F k)) :
    readerAt p P n k := by
  obtain ⟨T,e⟩ := a.1.repr
  exact ⟨T,by rwa [← e],by rwa [← e]⟩

set_option maxHeartbeats 8000000 in
theorem execD (p : Real M) (P : M.obj) (n : N M) (u : RV A r) (v : V A f) :
    D A fun t => executed p P n (r t) (f t) := by
  apply D.allN; apply D.imp; · fd
  obtain ⟨o,_,e⟩ := (joinV (RV.const p) u).bit.repr
  simp only [show ∀ x, bit (join p (r x)) = val M (o x) from fun x => congrFun e x]
  unfold Row Machine.entry; fx

theorem tracksD {l b : Γ → Fn M} (u : RV A r) (d : FnV A l) (e : FnV A b) :
    D A fun t => tracks (r t) (l t) (b t) := by
  obtain ⟨a,_,rfl⟩ := d.repr
  obtain ⟨c,_,rfl⟩ := e.repr
  obtain ⟨z,_,v⟩ := u.bit.repr
  unfold tracks sample Cyl
  simp only [show ∀ x, bit (r x) = val M (z x) from fun x => congrFun v x]
  repeat' first | with_reducible apply Num.tab | fo3

theorem readerD (p : Real M) (P : M.obj) (n : N M) (a : Num A i) :
    D A fun t => readerAt p P n (i t) := by
  apply D.ex
  have g := FnV.rd (V.last A)
  apply D.and (D.comp (FnV.fixed (bitIn p)) g)
  apply allR; apply D.all
  have y := (RV.view (V.last A.up)).up
  apply D.imp (execD p P n y (V.last _))
  exact tracksD y g.up.up (FnV.rd ((V.last _).rd a.up.up.up.v))

def branchValue (t : N M) := if lo t = 0 then lo (hi t) else hi (hi t)

theorem reader_step (a : executed p P n y F) (h : k < n)
    (ih : ∀ i, i < k → readerAt p P n i) : readerAt p P n k := by
  have same (x G) (v : executed p P n x G) := v k h
  rcases a k h with ⟨e,_⟩|⟨e,_⟩|⟨u,e,_⟩|⟨j,hj,t⟩|⟨j,l,hj,hl,t⟩|⟨j,l,m,hj,hl,hm,e,_⟩
  · apply reader_exists (oracle_comp p); intro x R v
    have b := same x R v; rw [e] at b
    rw [op0 b]; exact oracle_tracks _ _
  · apply reader_exists (ident.left.succ (o:=bit p)); intro x R v
    have b := same x R v; rw [e] at b
    rw [op1 b]
    intro i; simp only [sample,lo_cp,id_eq]
    exact ⟨fun _ => .inr trivial,0,fun _ _ => trivial⟩
  · apply reader_exists (kon (o:=bit p) (S u)); intro x R v
    have b := same x R v; rw [e] at b
    rw [op2 u b]; exact fun _ => ⟨fun _ => .inr rfl,0,fun _ _ => rfl⟩
  · obtain ⟨R,d,g⟩ := ih j hj
    rcases t with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩|⟨e,_⟩
    · apply reader_exists (unary_comp d ident.succ); intro x Q v
      have b := same x Q v; rw [e] at b
      rw [op3 j b]; exact unary_tracks (g _ _ v) _
    · apply reader_exists (unary_comp d ident.left); intro x Q v
      have b := same x Q v; rw [e] at b
      rw [op4 j b]; exact unary_tracks (g _ _ v) _
    · apply reader_exists (unary_comp d ident.right); intro x Q v
      have b := same x Q v; rw [e] at b
      rw [op5 j b]; exact unary_tracks (g _ _ v) _
    · apply reader_exists (search_comp d); intro x Q v
      have b := same x Q v; rw [e] at b
      exact search_tracks (g _ _ v) d.1 (op6 j b)
  · obtain ⟨R,d,g⟩ := ih j hj
    obtain ⟨Z,f,u⟩ := ih l hl
    rcases t with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩
    · apply reader_exists (apply_comp d f); intro x Q v
      have b := same x Q v; rw [e] at b
      rw [op7 j l b]; exact apply_tracks (g _ _ v) (u _ _ v)
    · apply reader_exists (couple_comp d f); intro x Q v
      have b := same x Q v; rw [e] at b
      rw [op8 j l b]; exact couple_tracks (g _ _ v) (u _ _ v)
    · apply reader_exists (iter_comp d f); intro x Q v
      have b := same x Q v; rw [e] at b
      rw [op9 j l b]
      exact recursion_tracks (g _ _ v) (u _ _ v) d.1 f.1 (fnVal M _)
  obtain ⟨R,d,g⟩ := ih j hj
  obtain ⟨Z,f,u⟩ := ih l hl
  obtain ⟨Y,r,w⟩ := ih m hm
  have dc : Computes (bit p) branchValue :=
    ident.left.ifz ident.right.left ident.right.right
  apply reader_exists (unary_comp (couple_comp d (couple_comp f r)) dc)
  intro x Q v
  have b := same x Q v; rw [e] at b
  rw [op10 j l m b]
  have s := unary_tracks (couple_tracks (g _ _ v) (couple_tracks (u _ _ v) (w _ _ v))) branchValue
  simp only [branchValue,lo_cp,hi_cp] at s
  exact s

end IU881.Freeze
