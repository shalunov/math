import SharpActualEMForcingType
import SharpActualEMMountedWords

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 19000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}}

private def emAddressList (V : ZFCModel.{0}) (P : V.obj → Prop)
    {n : Nat} (u : Fin n → V.obj) : Prop :=
  (∀ i, P (u i)) ∧ ∀ i j, i < j → V.mem (u i) (u j)

private def emAddressCons {X : Type} {n : Nat} (x : X) (u : Fin n → X) :
    Fin (n+1) → X := fun i => Fin.cases x u i

private theorem emAddressPrepend {P : V.obj → Prop} {n : Nat}
    {x : V.obj} {u : Fin n → V.obj} (px : P x) (pu : emAddressList V P u)
    (first : ∀ i, V.mem x (u i)) : emAddressList V P (emAddressCons x u) := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => exact px
    | succ i => exact pu.1 i
  · intro i j lt
    cases j using Fin.cases with
    | zero => exact (Nat.not_lt_zero i.val lt).elim
    | succ j =>
      cases i using Fin.cases with
      | zero => exact first j
      | succ i => exact pu.2 i j (Nat.lt_of_succ_lt_succ lt)

/-- Insert a single ambient natural, coalescing duplicates. Only the
length of the tuple is external. The addresses are compared in V. -/
private theorem emAddressInsert (P : V.obj → Prop) (nat : ∀ x, P x → V.mem x V.omega)
    {n : Nat} (u : Fin n → V.obj) (pu : emAddressList V P u)
    (x : V.obj) (px : P x) :
    ∃ m, ∃ v : Fin m → V.obj, emAddressList V P v ∧
      (∃ j, v j = x) ∧ ∀ i, ∃ j, v j = u i := by
  induction n generalizing P with
  | zero =>
    refine ⟨1,fun _ => x,⟨fun _ => px,?_⟩,⟨0,rfl⟩,fun i => Fin.elim0 i⟩
    intro i j lt
    omega
  | succ n ih =>
    have head := pu.1 0
    have hw := nat _ head
    rcases V.omega_ord.2.2 _ _ (nat _ px) hw with eq|xh|hx
    · exact ⟨_,u,pu,⟨0,eq.symm⟩,fun i => ⟨i,rfl⟩⟩
    · have first (i : Fin (n+1)) : V.mem x (u i) := by
        cases i using Fin.cases with
        | zero => exact xh
        | succ i =>
          exact V.omega_ord.2.1 _ (nat _ (pu.1 i.succ)) _
            (pu.2 0 i.succ (Nat.zero_lt_succ _)) _ xh
      exact ⟨_,emAddressCons x u,emAddressPrepend px pu first,
        ⟨0,rfl⟩,fun i => ⟨i.succ,rfl⟩⟩
    · let Q (z : V.obj) := P z ∧ V.mem (u 0) z
      let rest : Fin n → V.obj := fun i => u i.succ
      have qr : emAddressList V Q rest :=
        ⟨fun i => ⟨pu.1 i.succ,pu.2 0 i.succ (Nat.zero_lt_succ _)⟩,
          fun i j h => pu.2 _ _ (Nat.succ_lt_succ h)⟩
      obtain ⟨m,v,pv,⟨j,vj⟩,cover⟩ :=
        ih Q (fun _ p => nat _ p.1) rest qr ⟨px,hx⟩
      have lower : emAddressList V P v := ⟨fun a => (pv.1 a).1,pv.2⟩
      refine ⟨_,emAddressCons (u 0) v,emAddressPrepend head lower (fun a => (pv.1 a).2),
        ⟨j.succ,vj⟩,?_⟩
      intro i
      cases i using Fin.cases with
      | zero => exact ⟨0,rfl⟩
      | succ i =>
        obtain ⟨b,e⟩ := cover i
        exact ⟨b.succ,e⟩

/-- A finite collection of address requests can be met by positions in
one increasing tuple. Repeated requests can share a position. -/
theorem sharp_actual_em_word_addresses (P : V.obj → Prop)
    (nat : ∀ x, P x → V.mem x V.omega) (R : Nat → V.obj → Prop)
    (request : ∀ n, ∃ x, P x ∧ R n x) (k : Nat) :
    ∃ m, ∃ v : Fin m → V.obj, (∀ i, P (v i)) ∧
      (∀ i j, i < j → V.mem (v i) (v j)) ∧ ∀ n, n < k → ∃ i, R n (v i) := by
  induction k with
  | zero => exact ⟨0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun n h => (Nat.not_lt_zero n h).elim⟩
  | succ k ih =>
    obtain ⟨n,u,pu,inc,read⟩ := ih
    obtain ⟨x,px,r⟩ := request k
    obtain ⟨m,v,pv,⟨j,vj⟩,cover⟩ := emAddressInsert P nat u ⟨pu,inc⟩ x px
    refine ⟨m,v,pv.1,pv.2,fun l h => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with lk|rfl
    · obtain ⟨a,q⟩ := read l lk
      obtain ⟨b,e⟩ := cover a
      exact ⟨b,e.symm ▸ q⟩
    · exact ⟨j,vj.symm ▸ r⟩

variable {I J : V.obj → Prop} {B γ j U i g m Fixed Key Words Z α Y Z' α' Y' : V.obj}

/-- A mounted word is allowed to read the moving data in any order
and with repetitions. For each ordinary formula, sort only the addresses
actually needed for its finite prefix. The two named initial entries of g
and m are fixed, just like all the names in the fixed alphabet. -/
theorem sharp_actual_em_word_sequence
    (tail : forcingTail V I J (fun z => z = B) γ) (jj : J j)
    (q : sharpEMPointAssignment V B γ U i g)
    (mov : ∀ n, V.mem n V.omega → ¬ V.mem n (sharpTag V 2) →
      J (V.app g n) ∧ ¬ V.mem (V.app g n) j)
    (mount : SharpEMMount V V.omega g γ B Fixed Key Words Z α Y)
    (mount' : SharpEMMount V V.omega m γ B Fixed Key Words Z' α' Y')
    (same : ∀ n, V.mem n (sharpTag V 2) → V.app m n = V.app g n)
    (later' : ∀ n, V.mem n V.omega → ¬ V.mem n (sharpTag V 2) →
      J (V.app m n) ∧ ¬ V.mem (V.app m n) j)
    (inc : ∀ n l, V.mem n V.omega → V.mem l V.omega → ¬ V.mem n (sharpTag V 2) →
      V.mem n l → V.mem (V.app m n) (V.app m l)) :
    ∀ w, V.mem w Words → ∀ p : Formula,
      sharpClassSat V.mem I (sharpExternalEnv V (V.app α w)) p ↔
        sharpClassSat V.mem I (sharpExternalEnv V (V.app α' w)) p := by
  obtain ⟨oj,gj⟩ := tail.ord j jj
  have initial (l : V.obj) (hl : V.mem l (sharpTag V 2)) :
      V.app g l = B ∨ V.mem (V.app g l) j := by
    rcases (V.mem_succ (sharpTag V 1) l).mp hl with h|rfl
    · have e := ((V.mem_succ V.empty _).mp h).resolve_left (V.laws.empty_spec l)
      subst l
      exact .inl (map_at q.1 q.2.1)
    · exact .inr ((map_at q.1 q.2.2.1).symm ▸ gj)
  have names (x : V.obj) (xf : V.mem x Fixed) : x = B ∨ V.mem x j := by
    rcases (mount.names x).mp xf with xg|e
    · exact .inr (((V.mem_succ _ _).mp xg).elim (oj.1 _ gj _) (fun h => h.symm ▸ gj))
    · exact .inl e
  intro w ww p
  let P (l : V.obj) := V.mem l V.omega ∧ ¬ V.mem l (sharpTag V 2)
  have base : P (sharpTag V 2) :=
    ⟨emCompiler_sharp_tag_natural V 2,IU16410.not_self V _⟩
  let u := sharpExternalEnv V (V.app α w)
  let v := sharpExternalEnv V (V.app α' w)
  let R (n : Nat) (l : V.obj) :=
    (u n = v n ∧ (u n = B ∨ V.mem (u n) j)) ∨ V.app g l = u n ∧ V.app m l = v n
  have request (n : Nat) : ∃ l, P l ∧ R n l := by
    have nw := emCompiler_sharp_tag_natural V n
    obtain ⟨key,read⟩ := ((mount.words _).mp ww).2 _ nw
    rcases (mount.key _).mp key with ⟨l,lw,e⟩|⟨x,xf,e⟩
    · have eu : u n = V.app g l := mount.mov _ _ _ ww nw lw (e ▸ read)
      have ev : v n = V.app m l := mount'.mov _ _ _ ww nw lw (e ▸ read)
      by_cases hl : V.mem l (sharpTag V 2)
      · exact ⟨_,base,.inl ⟨eu.trans (ev.trans (same _ hl)).symm,eu.symm ▸ initial _ hl⟩⟩
      · exact ⟨l,⟨lw,hl⟩,.inr ⟨eu.symm,ev.symm⟩⟩
    · have eu : u n = x := mount.fix _ _ _ ww nw xf (e ▸ read)
      have ev : v n = x := mount'.fix _ _ _ ww nw xf (e ▸ read)
      exact ⟨_,base,.inl ⟨eu.trans ev.symm,eu.symm ▸ names _ xf⟩⟩
  obtain ⟨k,bound⟩ := sharp_actual_em_class_slots V p
  obtain ⟨d,r,pr,sorted,cover⟩ :=
    sharp_actual_em_word_addresses P (fun _ h => h.1) R request k
  let s : Fin d → V.obj := fun a => V.app g (r a)
  let t : Fin d → V.obj := fun a => V.app m (r a)
  have ls : later V J j s := by
    refine ⟨fun a => mov _ (pr a).1 (pr a).2,fun a b ab => ?_⟩
    exact q.2.2.2.2.2 _ _ _ _ (pr a).1 (pr b).1 (pr a).2 (pr b).2
      (sorted a b ab) (q.1.2 _ (pr a).1).2 (q.1.2 _ (pr b).1).2
  have lt : later V J j t := ⟨fun a => later' _ (pr a).1 (pr a).2,
    fun a b ab => inc _ _ (pr a).1 (pr b).1 (pr a).2 (sorted a b ab)⟩
  let clip (a : Nat → V.obj) (n : Nat) := if n < k then a n else B
  have eq (a : Nat → V.obj) : sharpClassSat V.mem I a p ↔ sharpClassSat V.mem I (clip a) p :=
    bound I a _ (fun _ h => (ite_eq_left h).symm)
  refine (eq u).trans ((tail.good j jj d s t ls lt (clip u) (clip v) ?_ p).trans (eq v).symm)
  intro n
  by_cases hn : n < k
  · simp only [clip,ite_eq_left hn]
    obtain ⟨a,fix|move⟩ := cover n hn
    · exact .inl fix
    · exact .inr ⟨a,move⟩
  · simp only [clip,ite_eq_right hn]
    exact .inl ⟨rfl,.inl rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
