import IU631ABound
open IU16410 IU823FO IU633FO Classical
open InvariantsUniversality.Chapter6.InternalJ
noncomputable section
namespace IU631Arbitrary
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {n k : N M} {A B D₀ K P X Y T U R F g f t x y z : M.obj}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000


/-- One bound valid for all distinct pairs in a full part of B.
The test is an internal formula on the support quotient. -/
theorem thinCap (ad : AD M) (J X : M.obj) (h : full M.mem B (quot M)) :
    ∃ R m, full M.mem R (quot M) ∧ M.sub R B ∧
      ∀ a b, M.mem a R → M.mem b R → a ≠ b → cap M J X a b = m := by
  obtain ⟨g,p,i,_⟩ := Equinumerous.reads (M:=M) h.2
  let rank := fun x y => cap M J X (read M g x) (read M g y)
  have d : RowTest M (fun a b c d => rank a b < rank c d) := by
    intro Γ C a b c d u v w r
    exact (capV J X ((V.const _).rd u) ((V.const _).rd v)).lt
      (capV J X ((V.const _).rd w) ((V.const _).rd r))
  obtain ⟨R,u,v,s,_,_,l⟩ := row_swap ad (T:=fun a b c d => rank a b < rank c d) d
  have f := (V.const g).rd (V.root M)
  refine ⟨img M R (read M g),rank u v,from33 (full_img f (to33 s)
    (fun _ hx => h.1 _ (p _ (s.1 _ hx))) (fun _ _ hx hy => i _ _ (s.1 _ hx) (s.1 _ hy))),?_,?_⟩
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := (img_mem R f a).mp ha
    exact p _ (s.1 _ hx)
  · intro a b ha hb ab
    obtain ⟨x,hx,rfl⟩ := (img_mem R f a).mp ha
    obtain ⟨y,hy,rfl⟩ := (img_mem R f b).mp hb
    have c := l _ _ hx hy (fun e => ab (congrArg _ e))
    change rank x y = rank u v
    rcases total (rank x y) (rank u v) with e|e
    · rcases total (rank u v) (rank x y) with t|t
      · exact anti e t
      · exact (ir _ (trans t (c.mp t))).elim
    · exact (ir _ (trans e (c.mpr e))).elim

theorem sizeEq (h : Size n A X) (k : Size n B Y) (s : M.sub X Y) : X = Y := by
  apply M.ext
  intro x
  refine ⟨s x,?_⟩
  intro hx
  apply Classical.byContradiction
  intro no
  obtain ⟨_,t,_⟩ := addOne (X:=Y) (T:=X) (k:=n) ⟨s,h.2⟩ hx no
  obtain ⟨g,e,_⟩ := fromSize t
  obtain ⟨a,ha,b⟩ := fresh (k:=n) (n:=S n) (X:=Y) (T:=Y)
    ⟨fun _ w => w,k.2⟩ ⟨g,e⟩ (next n)
  exact b ha

def Best (M : Model.{u}) (J U T : M.obj) :=
  triple M.mem U T ∧ ∀ D, triple M.mem U D → score M J T ≤ score M J D → D = T

def topTriple (M : Model.{u}) (J U : M.obj) := pick M.empty (Best M J U)

theorem topTripleV (M : Model.{u}) (J : M.obj) : V (base M) (topTriple M J) := by
  unfold topTriple
  apply V.pick (V.const _)
  unfold Best triple sub
  cap_def

theorem topTripleE {J : M.obj} (t : Best M J U T) : topTriple M J U = T := by
  apply pick_spec t
  intro D d
  rcases total (score M J T) (score M J D) with e|e
  · exact t.2 _ d.1 e
  · exact (d.2 _ t.1 (le_of_lt e)).symm

theorem extendTop {J : M.obj} (s : Size k B X)
    (r : M.sub R B) (t : triple M.mem R T)
    (bound : ∀ a b, M.mem a R → M.mem b R → a ≠ b → cap M J X a b = score M J T) :
    ∃ U, Size (S (S (S k))) B U ∧ topTriple M J U = T := by
  obtain ⟨w,x,y,z,xy,xz,yz,e⟩ := t
  have c : triple M.mem R T := ⟨w,x,y,z,xy,xz,yz,e⟩
  have rx := w x ((e _).mpr (.inl rfl))
  have ry := w y ((e _).mpr (.inr (.inl rfl)))
  have rz := w z ((e _).mpr (.inr (.inr rfl)))
  have out {a b D U} (ha : M.mem a R) (hb : M.mem b R) (ab : a ≠ b)
      (hd : triple M.mem U D) (le : score M J T ≤ score M J D)
      (sub : ∀ t, M.mem t D → Pool M X a b t) : False := by
    have l := ltCap (J:=J) s hd sub
    rw [bound a b ha hb ab] at l
    exact nlt le l
  have nx : ¬M.mem x X := by
    intro h
    apply out ry rz yz c (refl _)
    intro a ha
    rcases (e a).mp ha with rfl|a
    · exact .inl h
    · exact .inr a
  have ny : ¬M.mem y X := by
    intro h
    apply out rx rz xz c (refl _)
    intro a ha
    rcases (e a).mp ha with rfl|rfl|rfl
    · exact .inr (.inl rfl)
    · exact .inl h
    · exact .inr (.inr rfl)
  have nz' : ¬M.mem z X := by
    intro h
    apply out rx ry xy c (refl _)
    intro a ha
    rcases (e a).mp ha with rfl|rfl|rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · exact .inl h
  obtain ⟨Y,sY,l⟩ := addOne s (r _ rx) nx
  obtain ⟨Z,sZ,m⟩ := addOne sY (r _ ry)
    (fun h => ((l _).mp h).elim ny (Ne.symm xy))
  obtain ⟨U,sU,n⟩ := addOne sZ (r _ rz)
    (fun h => ((m _).mp h).elim (fun b => ((l _).mp b).elim nz' (Ne.symm xz)) (Ne.symm yz))
  have u (a) : M.mem a U ↔ M.mem a X ∨ a = x ∨ a = y ∨ a = z := by
    rw [n,m,l,or_assoc,or_assoc]
  refine ⟨U,sU,topTripleE ⟨⟨fun _ h => (u _).mpr (.inr ((e _).mp h)),x,y,z,xy,xz,yz,e⟩,?_⟩⟩
  intro D hd le
  have j (a) (h : M.mem a D) := (u _).mp (hd.1 a h)
  apply Eq.symm
  apply sizeEq (threeSize c) (threeSize hd)
  intro a ha
  apply Classical.byContradiction
  intro no
  rcases (e a).mp ha with rfl|rfl|rfl
  · apply out ry rz yz hd le
    intro t ht
    rcases j t ht with h|rfl|h
    · exact .inl h
    · exact (no ht).elim
    · exact .inr h
  · apply out rx rz xz hd le
    intro t ht
    rcases j t ht with h|h|rfl|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact (no ht).elim
    · exact .inr (.inr h)
  · apply out rx ry xy hd le
    intro t ht
    rcases j t ht with h|h|h|rfl
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
    · exact (no ht).elim

end IU631Arbitrary
