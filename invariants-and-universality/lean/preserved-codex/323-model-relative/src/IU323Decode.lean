import IU323Trace
open IU16410 IU823FO Classical
noncomputable section
namespace IU323
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c : M.obj} {f g : Γ → M.obj}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

def consTest (M : Model.{u}) (p x w : M.obj) := zip M x (zip M (sign M p x).v w)
theorem sign_mem (p x : M.obj) : M.mem (sign M p x).v (pairSm M 0 1) := by
  apply (M.pair_spec _ _ _).mpr
  unfold sign; split
  · exact .inr rfl
  · exact .inl rfl

theorem stepTest {U p x w : M.obj} {n : Nat} (hx : M.mem x U)
    (cx : M.mem x (C M)) (hw : M.mem w (tests M U n)) (cw : M.mem w (C M))
    (fit : fits M p n w) :
    M.mem (consTest M p x w) (tests M U (n+1)) ∧ fits M p (n+1) (consTest M p x w) :=
  ⟨memRect.mpr ⟨x,_,hx,memRect.mpr ⟨_,_,sign_mem p x,hw,rfl⟩,rfl⟩,
    ⟨_,_,cx,cw,fit,rfl⟩⟩

theorem decode {p q x w : M.obj} {n : Nat} (cx : M.mem x (C M)) (cw : M.mem w (C M))
    (fit : fits M q (n+1) (consTest M p x w)) :
    (M.mem x p ↔ M.mem x q) ∧ fits M q n w := by
  obtain ⟨y,z,cy,cz,fz,e⟩ := fit
  obtain ⟨rfl,h⟩ := zip_inj cy (zipC _ _) cx (zipC _ _) e
  obtain ⟨k,rfl⟩ := zip_inj (numC _) cz (numC _) cw h
  have u := N.ext k
  refine ⟨?_,fz⟩
  unfold sign at u
  split at u <;> split at u <;> simp_all only [nz,Ne.symm nz,iff_self]

theorem testHead {p x w U : M.obj} {n : Nat} (h : Small M U) (cx : M.mem x (C M))
    (k : M.mem (consTest M p x w) (tests M U (n+1))) : M.mem x U := by
  obtain ⟨y,z,hy,hz,e⟩ := memRect.mp k
  obtain ⟨b,c,_,_,rfl⟩ := memRect.mp hz
  exact (zip_inj (h.1 _ hy) (zipC _ _) cx (zipC _ _) e).1 ▸ hy

theorem replicateTest {p x U : M.obj} (h : Small M U) (hx : M.mem x U) (n : Nat) :
    ∃ z, M.mem z (tests M U n) ∧ fits M p n z := by
  induction n with
  | zero => exact ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),rfl⟩
  | succ n ih =>
    obtain ⟨w,hw,f⟩ := ih
    exact ⟨_,stepTest hx (h.1 _ hx) hw ((testSmall _ h.2).1 _ hw) f⟩

theorem sameUnion {F G : M.obj} {n : Nat}
    (h : Small M (M.sUnion F)) (k : Small M (M.sUnion G))
    (e : traces M (n+1) (M.sUnion F) F = traces M (n+1) (M.sUnion G) G) :
    M.sub (M.sUnion F) (M.sUnion G) := by
  intro x hx
  obtain ⟨p,hp,_⟩ := (M.union_spec _ _).mp hx
  obtain ⟨w,hw,fw⟩ := replicateTest (p:=p) h hx n
  have s := stepTest hx (h.1 _ hx) hw ((testSmall _ h.2).1 _ hw) fw
  have t := (memTraces (n+1)).mpr ⟨s.1,_,hp,s.2⟩
  rw [e] at t
  exact testHead k (h.1 _ hx) ((memTraces _).mp t).1

theorem separate {U p : M.obj} (h : Small M U) (hp : M.sub p U) (L : List M.obj)
    (hL : ∀ q ∈ L, M.sub q U ∧ p ≠ q) :
    ∃ z, M.mem z (tests M U L.length) ∧ fits M p L.length z ∧
      ∀ q ∈ L, ¬ fits M q L.length z := by
  induction L with
  | nil => exact ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),rfl,by simp⟩
  | cons q L ih =>
    obtain ⟨hq,ne⟩ := hL q (by simp)
    have d : ∃ x, M.mem x U ∧ ¬ (M.mem x p ↔ M.mem x q) := by
      apply byContradiction; intro w
      apply ne; apply M.ext
      intro x
      exact ⟨fun r => byContradiction fun s => w ⟨x,hp _ r,fun k => s (k.mp r)⟩,
        fun r => byContradiction fun s => w ⟨x,hq _ r,fun k => s (k.mpr r)⟩⟩
    obtain ⟨x,hx,dx⟩ := d
    obtain ⟨w,hw,fw,m⟩ := ih (fun _ hm => hL _ (List.mem_cons_of_mem _ hm))
    have cw := (testSmall _ h.2).1 _ hw
    have st := stepTest hx (h.1 _ hx) hw cw fw
    refine ⟨_,st.1,st.2,fun r hr fr => ?_⟩
    have t := decode (n:=L.length) (h.1 _ hx) cw fr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact dx t.1
    · exact m _ hr t.2

def Rows (M : Model.{u}) (n : Nat) (F : M.obj) :=
  ∃ L : List M.obj, L.length = n ∧ ∀ p, M.mem p F ↔ p ∈ L

theorem trace_inj {n : Nat} {F G : M.obj} (h : Small M (M.sUnion F)) (k : Small M (M.sUnion G))
    (f : Rows M n F) (g : Rows M n G)
    (e : traces M n (M.sUnion F) F = traces M n (M.sUnion G) G) : F = G := by
  have inc {p q : M.obj} (hp : Small M (M.sUnion p)) (hq : Small M (M.sUnion q))
      (l : Rows M n q)
      (eq : traces M n (M.sUnion p) p = traces M n (M.sUnion q) q) : M.sub p q := by
    obtain ⟨L,rfl,d⟩ := l
    intro r hr
    by_cases hn : r ∈ L
    · exact (d _).mpr hn
    cases L with
    | nil =>
      have u := (memTraces (M:=M) (a:=M.sUnion p) (b:=p) 0 (c:=(0 : N M).v)).mpr
        ⟨(M.pair_spec _ _ _).mpr (.inl rfl),r,hr,rfl⟩
      rw [show traces M 0 (M.sUnion p) p = _ from eq] at u
      obtain ⟨_,z,hz,_⟩ := (memTraces _).mp u
      exact (List.not_mem_nil ((d _).mp hz)).elim
    | cons y L =>
      have u := sameUnion (n:=L.length) hp hq eq
      have sr : M.sub r (M.sUnion q) := fun x hx => u _ ((M.union_spec _ _).mpr ⟨_,hr,hx⟩)
      obtain ⟨z,hz,fz,sepZ⟩ := separate hq sr (y::L) fun s hs =>
        ⟨fun _ ht => (M.union_spec _ _).mpr ⟨_,(d _).mpr hs,ht⟩,fun w => hn (w.symm ▸ hs)⟩
      have w := M.ext _ _ fun x => Iff.intro (u x) (sameUnion (n:=L.length) hq hp eq.symm x)
      rw [w] at eq
      have m := (memTraces _).mpr ⟨hz,_,hr,fz⟩
      rw [eq] at m
      obtain ⟨_,s,hs,fs⟩ := (memTraces _).mp m
      exact (sepZ _ ((d _).mp hs) fs).elim
  exact M.ext _ _ fun x => ⟨inc h k g e x,inc k h f e.symm x⟩

theorem unorderedBound (n : Nat)
    (h : ∀ F, M.mem F a → Small M (M.sUnion F) ∧ Rows M n F) : Emb M a (X M) := by
  apply emb (vpad (vtraces n (V.root M).su (V.root M)))
  have d (F : M.obj) (hf : M.mem F a) := traceSmall (b:=F) n (h F hf).1.2
  exact ⟨fun F hf => padX (d _ hf).2,fun F G hf hg e =>
    trace_inj (h _ hf).1 (h _ hg).1 (h _ hf).2 (h _ hg).2
      (pad_inj (d _ hf) (d _ hg) e)⟩

theorem fixedBound (n : Nat) (u : Small M b)
    (h : ∀ F, M.mem F a → M.sUnion F = b ∧ Rows M n F) : Emb M a (C M) := by
  obtain ⟨s,hs⟩ := (testSmall n u.2).2
  apply emb (vpattern s (vtraces n (V.const b) (V.root M)))
  refine ⟨fun F _ => patternC _ _,fun F G hf hg e => ?_⟩
  have d (F : M.obj) : M.sub (traces M n b F) (tests M b n) :=
    fun _ hx => ((memTraces _).mp hx).1
  apply trace_inj (by rw [(h _ hf).1]; exact u) (by rw [(h _ hg).1]; exact u)
    (h _ hf).2 (h _ hg).2
  rw [(h _ hf).1,(h _ hg).1]
  exact pattern_inj hs (d F) (d G) e

end IU323
