import GuestFormula16412

/-! An internal test for the existence of a cover with at most q hosts.
No normalization of the host or guest carriers is necessary. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3400000
namespace IU16410.Spectrum
open ZFCModel
universe u

variable {M : ZFCModel.{u}} {G H : GroupCode M} {l p q z : M.obj}

def EmbedTest (N : ZFCModel.{u}) (A m e B n d : N.obj) :=
  ∃ f, (N.Map f A B ∧ N.InjOn f A) ∧ N.atPair f e d ∧
    ∀ x y u a b, N.atPair f x a → N.atPair f y b → MulAt N m x y u →
      ∃ c, N.atPair f u c ∧ MulAt N n a b c

theorem embed_test :
    EmbedTest M G.carrier G.mul G.id H.carrier H.mul H.id ↔ ∃ f, Embedding G H f := by
  constructor
  · rintro ⟨f,⟨hf,inj⟩,id,mul⟩
    refine ⟨f,⟨hf,map_at hf id,?_⟩,inj⟩
    intro x y hx hy
    obtain ⟨_,u,v⟩ := mul _ _ _ _ _ (hf.2 _ hx).2 (hf.2 _ hy).2 (prod_graph G hx hy)
    exact (map_at hf u).trans (prod_unique H v).symm
  · rintro ⟨f,⟨hf,id,mul⟩,inj⟩
    refine ⟨f,⟨hf,inj⟩,?_,?_⟩
    · rw [← id]
      exact (hf.2 _ G.unit_mem).2
    · intro x y u a b ha hb hu
      have hx := (pair_domain hf ha).1
      have hy := (pair_domain hf hb).1
      rw [← prod_unique G hu,← map_at hf ha,← map_at hf hb]
      refine ⟨_,(hf.2 _ (prod_mem G hx hy)).2,?_⟩
      rw [mul _ _ hx hy]
      exact prod_graph H (hf.2 _ hx).1 (hf.2 _ hy).1

def IntoCode (N : ZFCModel.{u}) (A m e z : N.obj) :=
  ∃ B n d v a b, Table N B n d v ∧ a = N.ordered d v ∧ b = N.ordered n a ∧
    z = N.ordered B b ∧ EmbedTest N A m e B n d

theorem into_code :
    IntoCode M G.carrier G.mul G.id H.code ↔ ∃ f, Embedding G H f := by
  constructor
  · rintro ⟨B,n,d,v,_,_,h,rfl,rfl,e,em⟩
    have eq : H = groupOfTable h := group_injective e
    rw [eq]
    exact (embed_test (G := G) (H := groupOfTable h)).mp em
  · intro h
    exact ⟨_,_,_,_,_,_,table_of_group H,rfl,rfl,rfl,(embed_test (G := G) (H := H)).mpr h⟩

def CoverTest (N : ZFCModel.{u}) (o ω t d p l k q : N.obj) :=
  ∃ I X f, N.AtMost I q ∧ N.Map f I X ∧
    (∀ i c, N.atPair f i c → ∃ B, N.Equinum B k ∧ Valid N B c) ∧
    ∀ A m e v, Table N A m e v → N.AtMost A l → GuestTest N o ω t d p A m e v →
      ∃ i c, N.atPair f i c ∧ IntoCode N A m e c

theorem dEmbedTest (N : ZFCModel.{u}) (A m e B n d : Nat) :
    N.D (fun s => EmbedTest N (s A) (s m) (s e) (s B) (s n) (s d)) := by
  unfold EmbedTest MulAt
  sets16410

theorem dIntoCode (N : ZFCModel.{u}) (A m e z : Nat) :
    N.D (fun s => IntoCode N (s A) (s m) (s e) (s z)) := by
  unfold IntoCode
  repeat' first | apply dTable | apply dEmbedTest | apply D.orderedEq | apply D.both | apply D.some

theorem dCoverTest (N : ZFCModel.{u}) (o w t d p l k q : Nat) :
    N.D (fun s => CoverTest N (s o) (s w) (s t) (s d) (s p) (s l) (s k) (s q)) := by
  unfold CoverTest
  repeat' first | apply dIntoCode | apply dGuestTest | apply dTable | apply dValid |
    apply D.graph | apply D.atPair | apply D.equi | apply D.atMost | apply D.both |
    apply D.imp | apply D.some | apply D.every

def Achievable (N : ZFCModel.{u}) (p l q : N.obj) : Prop :=
  CoverTest N N.empty N.omega N.two (N.succ (N.succ N.two)) p l N.K q

theorem achievable (hp : M.mem p M.omega) :
    Achievable M p l q ↔
      ∃ A : HostList M, M.AtMost A.index q ∧ Covers (mode M p) l M.K A := by
  constructor
  · rintro ⟨I,X,f,small,hf,valid,cov⟩
    obtain ⟨dummy,_⟩ := power_group M M.empty
    have decode (i) : ∃ H : GroupCode M, M.mem i I →
        M.Equinum H.carrier M.K ∧ M.app f i = H.code := by
      by_cases hi : M.mem i I
      · obtain ⟨B,size,h⟩ := valid _ _ (hf.2 _ hi).2
        obtain ⟨H,eq,e⟩ := (valid_iff (M := M)).mp h
        exact ⟨H,fun _ => ⟨eq.symm ▸ size,e.symm⟩⟩
      · exact ⟨dummy,fun h => (hi h).elim⟩
    choose entry read using decode
    let A : HostList M := ⟨I,entry,f,X,hf,fun i hi => (read i hi).2⟩
    refine ⟨A,small,fun i hi => (read i hi).1,?_⟩
    intro G hg shape
    obtain ⟨i,c,hc,em⟩ := cov _ _ _ _ (table_of_group G) hg ((guest_test (G := G) hp).mpr shape)
    have hi := (pair_domain hf hc).1
    rw [← map_at hf hc,(read i hi).2] at em
    exact ⟨i,hi,(into_code (G := G) (H := entry i)).mp em⟩
  · rintro ⟨A,small,size,cov⟩
    obtain ⟨f,X,hf,read⟩ := A.graph
    refine ⟨A.index,X,f,small,hf,?_,?_⟩
    · intro i c hc
      have hi := (pair_domain hf hc).1
      exact ⟨_,size _ hi,(valid_iff (M := M)).mpr
        ⟨A.entry i,rfl,(read _ hi).symm.trans (map_at hf hc)⟩⟩
    · intro B m e v h le shape
      obtain ⟨i,hi,em⟩ := cov (groupOfTable h) le ((guest_test (G := groupOfTable h) hp).mp shape)
      refine ⟨i,_,(hf.2 _ hi).2,?_⟩
      rw [read _ hi]
      exact (into_code (G := groupOfTable h) (H := A.entry i)).mpr em

end IU16410.Spectrum
