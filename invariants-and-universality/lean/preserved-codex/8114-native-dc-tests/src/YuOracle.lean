import YuCompiler

/-! A finite three-counter oracle machine in M. A configuration packs
(pc,A,B,C). The instruction table is an internal numerical word. A zero
flag emits A before execution. Instructions may read x[A], increment A,
rotate the counters, or decrement A with a separate zero destination.
An out-of-range pc stops without emitting. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8114
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {f g : Γ → M.obj}

namespace Oracle
open Computes
variable {a b c d : Fn M} {X : Real M}

def cfg (p a b c : N M) := cp p (cp a (cp b c))
def act (x : Real M) (r a b c : N M) :=
  let p := lo r
  let m := hi r
  if lo m = 0 then cfg p (bit x a) b c
  else if lo (hi m) = 0 then cfg p (S a) b c
  else if lo (hi (hi m)) = 0 then cfg p b c a
  else if a = 0 then cfg (hi (hi (hi m))) a b c
  else cfg p (pred a) b c

def tick (x : Real M) (e s : N M) :=
  if lo s < lo e then act x (hi (look e (lo s))) (lo (hi s))
     (lo (hi (hi s))) (hi (hi (hi s))) else s

def run (x : Real M) (e j t : N M) :=
  iter (cfg 0 j 0 0) (fun _ => tick x e) t

def report (e s : N M) : N M :=
  if lo s < lo e then
    if lo (look e (lo s)) = 0 then cp 1 (lo (hi s)) else 0
  else 0

def counterOutput (x : Real M) (e j t : N M) := report e (run x e j t)

theorem oracle_read (x : Real M) (p u a b c : N M) :
    act x (cp p (cp 0 u)) a b c =
      cfg p (if M.mem a.v x.v then 1 else 0) b c := by
  simp only [act,lo_cp,hi_cp,ite_true,bit]

theorem tickPC (e : Computes (bit X) a) (z : Computes (bit X) b) :
    Computes (bit X) (fun i => tick X (a i) (b i)) := by
  have h := z.right.left
  have l := z.right.right.left
  have v := z.right.right.right
  have p := (e.look z.left).right.left
  have m := (e.look z.left).right.right
  have g := l.pair v
  exact z.left.iflt e.left
    (m.left.ifz (p.pair (((Computes.self (bitIn X)).ap h).pair g))
      (m.right.left.ifz (p.pair (h.succ.pair g))
        (m.right.right.left.ifz (p.pair (l.pair (v.pair h)))
          (h.ifz (m.right.right.right.pair (h.pair g))
            (p.pair (h.prev.pair g)))))) z

theorem tickStep (x : Real M) (e : N M) :
    Step (M:=M) (fun _ => tick x e) :=
  fun _ c => (FnV.fixed (tickPC (X:=x) (kon e) ident).1).call c

theorem runPC (e : Computes (bit X) a) (j : Computes (bit X) b) (t : Computes (bit X) c) :
    Computes (bit X) (fun i => run X (a i) (b i) (c i)) :=
  loop (s:=fun i _ => tick X (a i)) t
    ((kon 0).pair (j.pair ((kon 0).pair (kon 0)))) (tickPC (e.ap ident.left) ident.right.right)

theorem counterOutputPC (e : Computes (bit X) a) (j : Computes (bit X) b) (t : Computes (bit X) c) :
    Computes (bit X) (fun i => counterOutput X (a i) (b i) (c i)) := by
  have s := runPC e j t
  exact s.left.iflt e.left (((e.look s.left).left).ifz
    ((kon 1).pair s.right.left) (kon 0)) (kon 0)

theorem counterOutputD (x : Real M) (e : Num A i) (b : Num A j) (t : Num A k) :
    Num A (fun z => counterOutput x (i z) (j z) (k z)) := by
  have d := counterOutputPC (X:=x) ident.left ident.right.left ident.right.right
  simpa only [lo_cp,hi_cp] using
    (FnV.fixed d.1).call (e.cp (b.cp t))

theorem run_table (x : Real M) (e j t : N M) :
    ∃ F, Graph (run x e j) F ∧
      Trace (cfg 0 j 0 0) (fun _ => tick x e) t F ∧
      ∀ w, Trace (cfg 0 j 0 0) (fun _ => tick x e) t w →
        report e (val M w t) = counterOutput x e j t := by
  obtain ⟨F,g⟩ := (runPC (X:=x) (kon e) (kon j) ident).1
  change Graph (run x e j) F at g
  refine ⟨F,g,?_,fun w h => congrArg (report e) (h.unique).symm⟩
  rw [Trace,g.fun_eq]
  exact ⟨iter_zero _ (tickStep x e),fun i _ => iter_succ _ (tickStep x e) i⟩


/-- An additional entry format handles the native least-closed graph
directly. The test tries every internal proof table and numerical input.
Only a verified configuration returning a tagged word can emit. -/
def certReport (x : Real M) (p j t : N M) :=
  let w := cp 1 (hi (hi t))
  @ite _ (Finite.Verified x (lo t) ∧ Finite.Row (lo t) p (cp j (lo (hi t))) w) (Classical.propDecidable _) w 0

def output (x : Real M) (e j t : N M) :=
  if lo e = 0 then certReport x (hi e) j t else counterOutput x (hi e) j t

theorem outputPC (e : Computes (bit X) a) (j : Computes (bit X) b) (t : Computes (bit X) c) :
    Computes (bit X) (fun i => output X (a i) (b i) (c i)) := by
  have w := (kon (o:=bit X) 1).pair t.right.right
  have v := (Finite.verifiedPC X t.left).both
    (Finite.rowPC t.left e.right (j.pair t.right.left) w)
  exact e.left.ifz (v.choose w (kon 0)) (counterOutputPC e.right j t)

theorem outputD (x : Real M) (e : Num A i) (b : Num A j) (t : Num A k) :
    Num A (fun z => output x (i z) (j z) (k z)) := by
  have d := outputPC (X:=x) ident.left ident.right.left ident.right.right
  simpa only [lo_cp,hi_cp] using
    (FnV.fixed d.1).call (e.cp (b.cp t))

/-- Numerical test semantics. Input j enumerates cylinders at level j.
The bound quantifies over every internal horizon. -/
def Seen (x : Real M) (e j n : N M) (r : Real M) :=
  ∃ t, t < n ∧ lo (output x e j t) = 1 ∧ lo (hi (output x e j t)) ≤ n ∧
    InCyl r (hi (output x e j t))

def LevelOpen (x : Real M) (e j : N M) (r : Real M) :=
  ∃ t, lo (output x e j t) = 1 ∧ InCyl r (hi (output x e j t))

theorem seenD (x : Real M) (e : Num A i) (b : Num A j) (n : Num A k) (r : RV A y) :
    D A (fun z => Seen x (i z) (j z) (k z) (y z)) := by
  apply D.exN
  let t := Num.norm (V.last A)
  let c := outputD x e.up b.up t
  exact (t.lt n.up).and ((c.lo.eq (Num.const _)).and
    ((c.hi.lo.le n.up).and (inCylD r.up c.hi)))

theorem seenR (x : Real M) (e j n : N M) : Region M (Seen x e j n) :=
  fun r => seenD x (Num.const _) (Num.const _) (Num.const _) r

theorem seenL (x : Real M) (e j n : N M) : Local n (Seen x e j n) :=
  fun _ _ h ⟨t,u,v,w,c⟩ => ⟨t,u,v,w,c.transfer (h.mono w)⟩

theorem seen_mono {x r : Real M} {e j m n : N M} (l : m ≤ n) :
    Seen x e j m r → Seen x e j n r :=
  fun ⟨t,u,v,w,c⟩ => ⟨t,tll u l,v,ll w l,c⟩

theorem seen_iff (x r : Real M) (e j : N M) :
    LevelOpen x e j r ↔ ∃ n, Seen x e j n r := by
  constructor
  · rintro ⟨t,v,c⟩
    exact ⟨plus (S t) (lo (hi (output x e j t))),t,tll (next t) (leP _ _),v,leQ _ _,c⟩
  rintro ⟨_,t,_,v,_,c⟩
  exact ⟨t,v,c⟩

def Test (x : Real M) (e : N M) :=
  ∀ j n, stretch (size (Seen x e j n) n) (S j) ≤ pow n

def Random (x r : Real M) :=
  ∀ e, Test x e → ∃ j, ¬LevelOpen x e j r

end Oracle
end IU8114
