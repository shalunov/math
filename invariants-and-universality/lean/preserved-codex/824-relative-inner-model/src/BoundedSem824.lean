import LevelTruth824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

def expression (M : Sets.{u}) (c : M.obj) :=
  ∃ C, syntaxTree M C ∧ below M C M.omega c

def trueAt (M : Sets.{u}) (X p c s : M.obj) :=
  ∃ C T, syntaxTree M C ∧ below M C M.omega c ∧
    table M X p C M.omega T ∧ M.atPair T c s

def extendsTree (M : Sets.{u}) (C D : M.obj) :=
  ∀ i c, M.atPair C i c → M.atPair D i c

variable {X p C D a b c s T U n k : M.obj}
theorem enlarge (e : extendsTree M C D) (z : below M C n c) : below M D n c :=
  z.elim fun i t => ⟨i,t.1,e _ _ t.2⟩

theorem promote (e : extendsTree M C D) (z : legal M C n k a b) : legal M D n k a b := by
  rcases z with l|⟨m,u,v⟩|⟨m,u,v⟩
  · exact .inl l
  · exact .inr (.inl ⟨m,enlarge e u,enlarge e v⟩)
  · exact .inr (.inr ⟨m,enlarge e u,v⟩)

theorem restrict (e : extendsTree M C D) (u : table M X p D n U) : table M X p C n U :=
  fun _ t => u _ (enlarge e t)

include h
theorem merge (g : syntaxTree M C) (d : syntaxTree M D) :
    syntaxTree M (cup M C D) ∧ extendsTree M C (cup M C D) ∧ extendsTree M D (cup M C D) := by
  have v : extendsTree M C (cup M C D) := fun _ _ u => (cup_ok h ..).mpr (.inl u)
  have w : extendsTree M D (cup M C D) := fun _ _ u => (cup_ok h ..).mpr (.inr u)
  refine ⟨?_,v,w⟩
  intro i c t
  rcases (cup_ok h ..).mp t with t|t
  · obtain ⟨m,k,a,b,e,y⟩ := g i c t
    exact ⟨m,k,a,b,e,promote v y⟩
  · obtain ⟨m,k,a,b,e,y⟩ := d i c t
    exact ⟨m,k,a,b,e,promote w y⟩

theorem truth_iff (g : syntaxTree M C) (e : below M C M.omega c)
    (v : table M X p C M.omega T) (a : env M X s) :
    trueAt M X p c s ↔ M.atPair T c s := by
  refine ⟨?_,fun z => ⟨C,T,g,e,v,z⟩⟩
  rintro ⟨D,U,d,y,b,z⟩
  obtain ⟨m,j,k⟩ := merge h g d
  obtain ⟨V,w⟩ := truth_exists h m X p
  exact (truth_unique h g v (restrict j w) e a).mpr
    ((truth_unique h d b (restrict k w) y a).mp z)

theorem grow (g : syntaxTree M C) (nn : nat M n) (z : legal M C n k a b) :
    expression M (node M k a b) := by
  obtain ⟨D,e⟩ := Rank.adj h C n (node M k a b)
  have u : extendsTree M C D := fun _ _ m => (e ..).mpr (.inl m)
  refine ⟨D,?_,n,nn,(e ..).mpr (.inr ⟨rfl,rfl⟩)⟩
  intro i c m
  rcases (e ..).mp m with v|⟨rfl,rfl⟩
  · obtain ⟨t,l,x,y,r,d⟩ := g _ _ v
    exact ⟨t,l,x,y,r,promote u d⟩
  · exact ⟨nn,_,_,_,rfl,promote u z⟩

theorem atomic (t : atom M k) (u : nat M a) (v : nat M b) :
    expression M (node M k a b) :=
  grow h (C := M.empty) (fun _ _ m => False.elim (h.empty_spec _ m))
    h.zero_nat (.inl ⟨t,u,v⟩)

theorem imply (u : expression M a) (v : expression M b) :
    expression M (node M (number M 3) a b) := by
  obtain ⟨C,g,i,ni,e⟩ := u
  obtain ⟨D,d,j,nj,t⟩ := v
  obtain ⟨m,l,r⟩ := merge h g d
  obtain ⟨n,nn,ii,jj⟩ : ∃ n, nat M n ∧ M.mem i n ∧ M.mem j n := by
    rcases h.compare (ZF.downward h.omega_ord ni) (ZF.downward h.omega_ord nj) with rfl|q|q
    · exact ⟨_,h.succ_nat ni,(h.succ_iff ..).mpr (.inl rfl),(h.succ_iff ..).mpr (.inl rfl)⟩
    · exact ⟨_,h.succ_nat nj,(h.succ_iff ..).mpr (.inr q),(h.succ_iff ..).mpr (.inl rfl)⟩
    · exact ⟨_,h.succ_nat ni,(h.succ_iff ..).mpr (.inl rfl),(h.succ_iff ..).mpr (.inr q)⟩
  exact grow h m nn (.inr (.inl ⟨rfl,⟨_,ii,l _ _ e⟩,⟨_,jj,r _ _ t⟩⟩))

theorem quantify (u : expression M a) : expression M (node M (number M 4) a a) := by
  obtain ⟨C,g,i,ni,e⟩ := u
  exact grow h g (h.succ_nat ni) (.inr (.inr ⟨rfl,⟨i,(h.succ_iff ..).mpr (.inl rfl),e⟩,rfl⟩))
end Brief824.Relative
