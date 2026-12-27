import IU8101PRecovery
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R x y K z : M.obj}

theorem packed_le (p : Codes M X Dm C R)
    (hx : M.mem x (Part M X M.omega)) (hy : M.mem y (Part M X M.omega))
    (e : M.sub (pack M Dm C M.omega x) (pack M Dm C M.omega y)) : x = y := by
  obtain ⟨a,b⟩ := (mem_part _ _ _ _).mp hx
  obtain ⟨c,d⟩ := (mem_part _ _ _ _).mp hy
  apply On.ext a c
  intro k hk
  let i : N M := ⟨k,hk⟩
  obtain ⟨_,centres,dense,sepY,triangle⟩ := (p.atCoord i).dense
  apply sepY _ _ (b _ hk) (d _ hk)
  intro n
  obtain ⟨j,hj⟩ := dense _ (b _ hk) (S n)
  apply triangle n _ _ _ (b _ hk) (d _ hk) (centres j) hj
  rw [←code_bit,←slice_pack Dm C M.omega y i hk,slice_bit]
  apply e
  rwa [←slice_bit,slice_pack _ _ _ _ _ hk,code_bit]

def Following (M : Model.{u}) (Dm C z x : M.obj) (n : N M) :=
  ∀ i : N M, i < n → M.mem i.v z → M.mem i.v (pack M Dm C M.omega x)

theorem followingD (Dm C : M.obj) {z x : Γ → M.obj} {n : Γ → N M}
    (a : V A z) (b : V A x) (d : Num A n) :
    D A (fun t => Following M Dm C (z t) (x t) (n t)) := by
  apply D.allN
  let i := Num.norm (V.last A)
  exact (i.lt d.up).imp ((i.v.mem a.up).imp (i.v.mem (packV (V.const _) (V.const _) (V.const _) b.up)))

theorem following_open (p : Codes M X Dm C R) (hx : M.mem x (Part M X M.omega)) (n : N M)
    (e : Following M Dm C z x n) : ∃ m : N M, ∀ y, M.mem y (Part M X M.omega) →
      (∀ i : N M, i < m → Close M (read M Dm i.v) m (read M x i.v) (read M y i.v)) →
      Following M Dm C z y n := by
  let P := fun k => Following M Dm C z x k → ∃ m : N M, ∀ y, M.mem y (Part M X M.omega) →
      (∀ i : N M, i < m → Close M (read M Dm i.v) m (read M x i.v) (read M y i.v)) →
      Following M Dm C z y k
  have r : D (base M) (fun a => P (asN M a)) := by
    unfold P Close Sets.atPair
    repeat' first | with_reducible apply followingD | fo2
  refine D.ind (r:=P) r (fun _ => ⟨0,fun _ _ _ i h => (lt0 i h).elim⟩) ?_ n e
  intro k ih l
  obtain ⟨m,t⟩ := ih (fun i h => l i (ltS.mpr (.inr h)))
  by_cases w : M.mem k.v z
  · let i := lo k
    have a := (pack_bit _ _ _ _ _ _).mp (l k (next k) w)
    have b := (mem_code _ _ _ _ _).mp a.2
    rw [asN_v] at b
    have d := p.atCoord i
    have hx' := ((mem_part _ _ _ _).mp hx).2 _ a.1
    obtain ⟨j,u⟩ := ball_open d.dist hx' (d.dense.2.1 (hi (hi k))) b.2
    refine ⟨plus m (plus (S i) j),fun y hy g k' h' b' => ?_⟩
    rcases ltS.mp h' with rfl|h
    · refine (pack_bit _ _ _ _ _ _).mpr ⟨a.1,?_⟩
      rw [mem_code,asN_v]
      have hy' := ((mem_part _ _ _ _).mp hy).2 _ a.1
      exact ⟨(hi _).ok,u _ hy' (d.dist.antitone hx' hy' (ll (leQ _ _) (leQ _ _))
        (g i (Sle.mp (ll (leP _ _) (leQ _ _)))))⟩
    exact t y hy (fun a ha => (p.atCoord a).dist.antitone (((mem_part _ _ _ _).mp hx).2 _ a.ok)
      (((mem_part _ _ _ _).mp hy).2 _ a.ok) (leP _ _) (g a (tll ha (leP _ _)))) _ h b'
  refine ⟨m,fun y hy g k' h' b' => t y hy g k' ?_ b'⟩
  exact (ltS.mp h').resolve_left (fun h => w (h ▸ b'))

def opensFor (M : Model.{u}) (X Dm C K : M.obj) (n : N M) :=
  Chart.part M (Part M X M.omega) (fun x => ∃ z, M.mem z K ∧ Following M Dm C z x n)

theorem vOpensFor (X Dm C : M.obj) {K : Γ → M.obj} {n : Γ → N M} (a : V A K) (b : Num A n) :
    V A (fun u => opensFor M X Dm C (K u) (n u)) := by
  apply vPart (V.const _)
  apply D.ex
  exact ((V.last _).mem a.up.up.up).and (followingD _ _ (V.last _) (V.last _).up b.up.up.up)

theorem opensFor_spec (X Dm C K x : M.obj) (n : N M) :
    M.mem x (opensFor M X Dm C K n) ↔ M.mem x (Part M X M.omega) ∧
      ∃ z, M.mem z K ∧ Following M Dm C z x n :=
  Chart.part_spec (D.ex (((V.last _).mem (V.const _)).and
    (followingD _ _ (V.last _) (V.root M).up (Num.const _)))) _

def openList (M : Model.{u}) (X Dm C K : M.obj) :=
  tab M M.omega fun z => opensFor M X Dm C K (asN M z)

theorem vOpenList (X Dm C : M.obj) {K : Γ → M.obj} (a : V A K) :
    V A (fun u => openList M X Dm C (K u)) :=
  vTab (V.const _) (vOpensFor _ _ _ a.up.up.up (Num.norm (V.last _)))


theorem compact_positive (x : M.obj) (s : M.sub K (IU882.C M))
    (c : TapeOpen M (fun z => ¬ M.mem z.v K))
    (h : ∀ n : N M, ∃ z, M.mem z K ∧ ∀ i : N M, i < n → M.mem i.v z → M.mem i.v x) :
    ∃ z, M.mem z K ∧ M.sub z x := by
  by_contra no
  let F := fun a => Chart.part M (IU882.C M) (fun z => M.mem a z ∧ ¬ M.mem a x)
  let G := tab M M.omega F
  have d : V (base M) F := vPart (V.const _) (((V.root M).up.up.mem (V.last _)).and
    ((V.root M).up.up.mem (V.const _)).neg)
  have j (i : N M) (z : Real M) : M.mem z.v (read M G i.v) ↔ M.mem i.v z.v ∧ ¬ M.mem i.v x := by
    unfold G
    rw [(tab_spec _ d).2 _ i.ok,Chart.part_spec (((V.const i.v).mem (V.root M)).and
      ((V.const i.v).mem (V.const x)).neg),and_iff_right ((IU882.C_spec _).mpr ⟨z,rfl⟩)]
  have o (i : N M) : TapeOpen M (fun z => M.mem z.v (read M G i.v)) := by
    intro z hz
    obtain ⟨b,r⟩ := (j i z).mp hz
    refine ⟨S i,fun y t => (j i y).mpr ⟨?_,r⟩⟩
    by_contra l
    have a := t i (next i)
    rw [bit,bit,ite_eq_left b,ite_eq_right l] at a
    apply lt0 0; change S (0 : N M) = 0 at a; have t := next (0 : N M); rwa [a] at t
  have u (z : Real M) (e : M.mem z.v K) : ∃ i : N M, M.mem z.v (read M G i.v) := by
    by_contra l
    apply no
    refine ⟨z.v,e,fun a b => ?_⟩
    by_contra y
    exact l ⟨⟨a,z.sub _ b⟩,(j _ _).mpr ⟨b,y⟩⟩
  obtain ⟨n,t⟩ := compact_countable_open_cover c o u
  obtain ⟨z,b,l⟩ := h n
  obtain ⟨w,rfl⟩ := (IU882.C_spec _).mp (s _ b)
  obtain ⟨i,e,r⟩ := t w b
  exact ((j _ _).mp r).2 (l i e ((j _ _).mp r).1)

theorem closed_delta (p : Codes M X Dm C R) (k : Native M K) (s : M.sub K (supported M X Dm C))
    (c : TapeOpen M (fun z => ¬ M.mem z.v K)) :
    Delta M X Dm (back M (Part M X M.omega) (pack M Dm C M.omega) K) (openList M X Dm C K) := by
  have r := tab_spec M.omega (vOpensFor X Dm C (V.const K) (Num.norm (V.root M)))
  have j (n : N M) (x : M.obj) : M.mem x (read M (openList M X Dm C K) n.v) ↔
      M.mem x (Part M X M.omega) ∧ ∃ z, M.mem z K ∧ Following M Dm C z x n := by
    unfold openList
    rw [r.2 _ n.ok,asN_v,opensFor_spec]
  refine ⟨stream_native (pi_stream p _) k,r.1,?_,?_,?_⟩
  · intro n x b
    obtain ⟨hx,z,hz,g⟩ := (j n x.val).mp b
    obtain ⟨m,t⟩ := following_open p hx n g
    exact ⟨m,fun y f => (j n y.val).mpr ⟨y.property,z,hz,t y.val y.property (fun i => f i i.ok)⟩⟩
  · intro i l u x h
    obtain ⟨a,z,b,f⟩ := (j l x).mp h
    exact (j _ _).mpr ⟨a,z,b,fun y t => f y (tll t u)⟩
  intro x
  rw [back_spec (pi_stream p _).defn]
  refine ⟨fun a n => (j _ _).mpr ⟨a.1,_,a.2,fun _ _ b => b⟩,fun a => ?_⟩
  have hx := ((j 0 x).mp (a 0)).1
  obtain ⟨z,b,l⟩ := compact_positive (pack M Dm C M.omega x) (native_event k) c
    (fun n => ((j n x).mp (a n)).2)
  obtain ⟨y,t,rfl⟩ := (support_range p z).mp (s _ b)
  rw [packed_le p t hx l] at b
  exact ⟨hx,b⟩

end IU8101.FO.Probability
