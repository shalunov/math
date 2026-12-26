import IU4102AddressPath
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- A purely internal membership formula takes a candidate value, its
ordinal stage and the actual graph of all earlier values. -/
def FuncStep (p : F) (s : Nat → V) (b r y : V) : Prop :=
  sat p (push y (push b (push r s)))

def funcStepF (p : F) (b r y off : Nat) : F :=
  reindex (fun n => match n with
    | 0 => y | 1 => b | 2 => r | n+3 => off+n) p

theorem funcStepS (p : F) (s : Nat → V) (b r y off : Nat) :
    sat (funcStepF p b r y off) s ↔
      FuncStep p (fun n => s (off+n)) (s b) (s r) (s y) := by
  apply reindexSat
  intro n
  rcases n with _|_|_|n <;> rfl

def rankFamF (b f : Nat) : F :=
  both (.all (.imp (.mem 0 (f+1)) (ex (ex (both (.mem 1 (b+3)) (pairF 2 1 0))))))
    (.all (.imp (.mem 0 (b+1)) (ex (.all (iffF (valF (f+3) 2 0) (.eq 0 1))))))

theorem rankFamS (s : Nat → V) (b f : Nat) :
    sat (rankFamF b f) s ↔ fam (s f) (el (s b)) := by
  simp only [rankFamF,fam,graph,el,andS,sat,exS,pairS,iffS,valS,push,true_and]

def RecGraph (p : F) (s : Nat → V) (b f : V) : Prop :=
  fam f (el b) ∧ ∀ i y, i ∈ b → val f i y → ∃ r, past f i r ∧ FuncStep p s i r y

def recGraphF (p : F) (b f off : Nat) : F :=
  both (rankFamF b f) (.all (.all (.imp (.mem 1 (b+2)) (.imp (valF (f+2) 1 0)
    (ex (both (pastF (f+3) 2 0) (funcStepF p 2 0 1 (off+3))))))))

theorem recGraphS (p : F) (s : Nat → V) (b f off : Nat) :
    sat (recGraphF p b f off) s ↔ RecGraph p (fun n => s (off+n)) (s b) (s f) := by
  simp only [recGraphF,RecGraph,andS,rankFamS,sat,valS,exS,pastS,funcStepS,push,Nat.add_assoc,
    Nat.add_comm 3]
  rfl

/-- Unbounded functional transfinite recursion using internal Replacement,
rather than the bounded stage-membership table used for the cap proof. -/
def RecTotal (p : F) (s : Nat → V) (a : V) : Prop :=
  ∀ b r, le b a → RecGraph p s b r → ∃ y, ∀ z, FuncStep p s b r z ↔ z = y

theorem pastEqualityFromValues (H : ZF V) {i f g r t : V}
    (pr : past f i r) (pt : past g i t)
    (same : ∀ k, k ∈ i → ∀ x, val f k x ↔ val g k x) : r = t := by
  apply ext H
  intro a
  refine ⟨?_,?_⟩
  · intro ar
    obtain ⟨af,k,ki,x,kx⟩ := (pr a).mp ar
    obtain ⟨b,bg,bx⟩ := (same k ki x).mp ⟨a,af,kx⟩
    exact (pt a).mpr ⟨(pairEq H bx kx) ▸ bg,k,ki,x,kx⟩
  · intro at'
    obtain ⟨ag,k,ki,x,kx⟩ := (pt a).mp at'
    obtain ⟨b,bf,bx⟩ := (same k ki x).mpr ⟨a,ag,kx⟩
    exact (pr a).mpr ⟨(pairEq H bx kx) ▸ bf,k,ki,x,kx⟩

theorem pastOfPast {f r t i j : V}
    (rF : past f i r) (tR : past r j t) (ji : sub j i) : past f j t := by
  intro x
  constructor
  · rintro hx
    obtain ⟨xr,k,kj,z,kp⟩ := (tR x).mp hx
    exact ⟨((rF x).mp xr).1,k,kj,z,kp⟩
  · rintro ⟨xf,k,kj,z,kp⟩
    exact (tR x).mpr ⟨(rF x).mpr ⟨xf,k,ji k kj,z,kp⟩,k,kj,z,kp⟩

theorem recRestrict {p : F} {s : Nat → V} {b f i r : V}
    (ofB : ord b) (ib : i ∈ b) (h : RecGraph p s b f) (pr : past f i r) :
    RecGraph p s i r := by
  have si : sub i b := ofB.1 i ib
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro u hu
    obtain ⟨uf,k,ki,z,kz⟩ := (pr u).mp hu
    exact ⟨k,z,ki,trivial,kz⟩
  · intro k ki
    obtain ⟨z,hz⟩ := h.1.2 k (si k ki)
    exact ⟨z,fun y => valPast pr |>.trans ((and_iff_right ki).trans (hz y))⟩
  · intro j y ji jy
    obtain ⟨t,pt,st⟩ := h.2 j y (si j ji) ((valPast pr).mp jy).2
    have sj : sub j i := ofB.2 i ib j ji
    have pt' : past r j t := by
      intro x
      refine (pt x).trans ⟨?_,?_⟩
      · rintro ⟨xf,k,kj,z,kz⟩
        exact ⟨(pr x).mpr ⟨xf,k,sj k kj,z,kz⟩,k,kj,z,kz⟩
      · rintro ⟨xr,k,kj,z,kz⟩
        exact ⟨((pr x).mp xr).1,k,kj,z,kz⟩
    exact ⟨t,pt',st⟩

theorem recUnique (H : ZF V) {p : F} {s : Nat → V} {a b f g : V}
    (oa : ord a) (ba : le b a) (tot : RecTotal p s a)
    (hf : RecGraph p s b f) (hg : RecGraph p s b g) : f = g := by
  have ob := leOrd oa ba
  let bad := fun i : V => ∃ x, val f i x ∧ ¬val g i x
  obtain ⟨D,hD⟩ := sep H b bad
    (ex (both (valF 2 1 0) (.imp (valF 3 1 0) .bot))) (push f fun _ => g)
    (by intro; simp only [bad,sat,exS,andS,valS,push,Not])
  have good : void D := by
    apply Classical.byContradiction
    intro h
    obtain ⟨i,hi,min'⟩ := H.2.1 D h
    obtain ⟨ib,x,fx,gx⟩ := (hD i).mp hi
    have agree (k : V) (ki : k ∈ i) (z : V) : val f k z ↔ val g k z := by
      have kb := ob.1 i ib k ki
      have fwd (t : V) (ht : val f k t) : val g k t :=
        Classical.byContradiction fun n => min' k ki ((hD k).mpr ⟨kb,t,ht,n⟩)
      exact ⟨fwd z,fun h' => by
        obtain ⟨y,hy⟩ := total hf.1 kb
        exact (unique hg.1 (fwd y hy) h') ▸ hy⟩
    obtain ⟨r,pr,sr⟩ := hf.2 i x ib fx
    obtain ⟨y,gy⟩ := total hg.1 ib
    obtain ⟨t,pt,st⟩ := hg.2 i y ib gy
    have e := pastEqualityFromValues H pr pt agree
    subst t
    obtain ⟨u,hu⟩ := tot i r (.inl (subOfLe oa ba i ib))
      (recRestrict ob ib hf pr)
    exact gx (((hu y).mp st |>.trans ((hu x).mp sr).symm) ▸ gy)
  have vals (i x : V) : val f i x ↔ val g i x := by
    have fwd (t : V) (ft : val f i t) : val g i t :=
      Classical.byContradiction fun n => good i ((hD i).mpr ⟨(typed hf.1 ft).1,t,ft,n⟩)
    exact ⟨fwd x,fun gx => by
      obtain ⟨y,hy⟩ := total hf.1 (typed hg.1 gx).1
      exact (unique hg.1 (fwd y hy) gx) ▸ hy⟩
  apply ext H
  intro u
  refine ⟨?_,?_⟩
  · intro uf
    obtain ⟨i,x,_,_,p'⟩ := hf.1.1 u uf
    obtain ⟨t,ht,t'⟩ := (vals i x).mp ⟨u,uf,p'⟩
    exact (pairEq H t' p') ▸ ht
  · intro ug
    obtain ⟨i,x,_,_,p'⟩ := hg.1.1 u ug
    obtain ⟨t,ht,t'⟩ := (vals i x).mpr ⟨u,ug,p'⟩
    exact (pairEq H t' p') ▸ ht

def FromRecGraph (p : F) (s : Nat → V) (i y : V) : Prop :=
  ∃ r, RecGraph p s i r ∧ FuncStep p s i r y

def fromRecGraphF (p : F) (i y off : Nat) : F :=
  ex (both (recGraphF p (i+1) 0 (off+1)) (funcStepF p (i+1) 0 (y+1) (off+1)))

theorem fromRecGraphS (p : F) (s : Nat → V) (i y off : Nat) :
    sat (fromRecGraphF p i y off) s ↔ FromRecGraph p (fun n => s (off+n)) (s i) (s y) := by
  simp only [fromRecGraphF,FromRecGraph,exS,andS,recGraphS,funcStepS,push,Nat.add_assoc,
    Nat.add_comm 1]
  rfl

theorem recBuild (H : ZF V) {p : F} {s : Nat → V} {a b : V}
    (oa : ord a) (ba : le b a) (tot : RecTotal p s a)
    (prev : ∀ i, i ∈ b → ∃ r, RecGraph p s i r) : ∃ f, RecGraph p s b f := by
  have ob := leOrd oa ba
  have subb := subOfLe oa ba
  obtain ⟨f,hf,ef⟩ := makeGraph (A := el b) (B := fun _ => True)
    H ⟨b,fun _ => Iff.rfl⟩ (FromRecGraph p s)
    (ex (both (pairF 1 2 0) (fromRecGraphF p 2 0 3))) s
    (by intros; simp only [exS,andS,pairS,fromRecGraphS,Nat.add_comm 3,push]) (fun _ _ _ _ => trivial)
    (by
      intro i hi
      obtain ⟨r,hr⟩ := prev i hi
      have ia : le i a := .inl (subb i hi)
      obtain ⟨y,hy⟩ := tot i r ia hr
      refine ⟨y,fun z => ⟨?_,fun e => ⟨r,hr,(hy z).mpr e⟩⟩⟩
      rintro ⟨t,ht,hz⟩
      exact (hy z).mp ((recUnique H oa ia tot ht hr) ▸ hz))
  refine ⟨f,hf,?_⟩
  intro j y jb fy
  obtain ⟨_,r,hr,step⟩ := (ef j y).mp fy
  obtain ⟨t,pt⟩ := pastExists H f j
  have oj := ordMember ob jb
  have subr (i : V) (ij : i ∈ j) : i ∈ b := ob.1 j jb i ij
  have gval (i : V) (ij : i ∈ j) (x : V) : val f i x ↔ val r i x := by
    obtain ⟨z,rz⟩ := total hr.1 ij
    obtain ⟨u,pu,sz⟩ := hr.2 i z ij rz
    have fz : val f i z := (ef i z).mpr ⟨subr i ij,u,recRestrict oj ij hr pu,sz⟩
    exact ⟨fun h => (unique hf h fz).symm ▸ rz,
      fun h => (unique hr.1 h rz).symm ▸ fz⟩
  have self : past r j r := by
    intro e
    refine ⟨?_,And.left⟩
    intro he
    obtain ⟨k,z,kj,_,e'⟩ := hr.1.1 e he
    exact ⟨he,k,kj,z,e'⟩
  exact ⟨r,(pastEqualityFromValues H pt self gval) ▸ pt,step⟩

theorem internalFunctionalRecursion (H : ZF V) {p : F} {s : Nat → V} {a : V}
    (oa : ord a) (tot : RecTotal p s a) :
    ∀ b, le b a → ∃ f, RecGraph p s b f := by
  obtain ⟨A,hA⟩ := adjunction H a a
  obtain ⟨D,hD⟩ := sep H A (fun i => ¬ ∃ f, RecGraph p s i f)
    (.imp (ex (recGraphF p 1 0 2)) .bot) s
    (by intro; simp only [sat,exS,recGraphS,Nat.add_comm 2,push,Not])
  intro b ba
  apply Classical.byContradiction
  intro bad
  have bD := (hD b).mpr ⟨(hA b).mpr ba,bad⟩
  obtain ⟨i,hi,q⟩ := H.2.1 D (fun m => m b bD)
  have ia := (hA i).mp ((hD i).mp hi).1
  have ni := ((hD i).mp hi).2
  apply ni
  exact recBuild H oa ia tot (fun j ji => Classical.byContradiction fun n =>
    q j ji ((hD j).mpr ⟨(hA j).mpr (.inl (subOfLe oa ia j ji)),n⟩))

end IU4102.Native
