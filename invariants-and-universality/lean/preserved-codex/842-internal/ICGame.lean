import ICFlow

/-! Number games with an internal table of legal bids and an internal
response relation. The first invalid move loses. -/
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k l n m f g p q v t s U B A T C : V}

def allowed (U x y a : V) := ∃ p, op x y p ∧ G U p a
def bid (w U x y i : V) :=
  ∃ u v a, seq w i u ∧ sub u x ∧ seq w i v ∧ sub v y ∧ G x i a ∧ allowed U u v a
def reply (B x y i : V) := ∃ a b, G x i a ∧ G y i b ∧ G B a b
def clean (w U B x y n : V) :=
  ∀ i, e i n → bid w U x y i ∧ reply B x y i
def followI (w T x y n : V) :=
  ∀ i, e i n → ∃ v a, seq w i v ∧ sub v y ∧ G T v a ∧ G x i a
def followII (w T x y n : V) :=
  ∀ i, e i n → ∃ j u b, succ i j ∧ seq w j u ∧ sub u x ∧ G T u b ∧ G y i b
def outcome (z A y : V) := ∃ t, bits z y t ∧ e t A
def wins (z w U B A x y : V) :=
  (∃ i, N w i ∧ clean w U B x y i ∧ bid w U x y i ∧ ¬ reply B x y i) ∨
    (clean w U B x y w ∧ outcome z A y)

theorem clean.lift (v : clean w U B x y n) (xu : sub x a) (yv : sub y b) :
    clean w U B a b n := by
  intro i ni
  obtain ⟨⟨r,s,t,pr,rx,ps,sy,it,m⟩,⟨l,k,il,ik,lk⟩⟩ := v i ni
  exact ⟨⟨r,s,t,pr,rx.trans xu,ps,sy.trans yv,it.liftSub xu,m⟩,
    ⟨l,k,il.liftSub xu,ik.liftSub yv,lk⟩⟩

theorem clean.extend (v : clean w U B x y i) (ij : succ i j)
    (px : seq w i x) (py : seq w i y) (xu : sub x a) (yv : sub y b)
    (it : G a i t) (is' : G b i s) (ok : allowed U x y t) (ts : G B t s) :
    clean w U B a b j := by
  intro k kj
  rcases (ij k).mp kj with ki|rfl
  · exact v.lift xu yv _ ki
  · exact ⟨⟨x,y,t,px,xu,py,yv,it,ok⟩,t,s,it,is',ts⟩

namespace ZF
variable (h : ZF z w)
include h

theorem lengthen (px : seq w i x) (ni : N w i) : ∃ a, play w a ∧ sub x a := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨a,pa,p⟩ := h.graph w w (fun j b => G x j b ∨ (¬e j i ∧ b = z)) (by fm)
    (by
      intro j _
      by_cases ji : e j i
      · obtain ⟨b,jb⟩ := fn.val px ji
        exact ⟨b,⟨(fn.typed px jb).2,.inl jb⟩,fun _ u => fn.unique px
          (u.2.resolve_right fun v => v.1 ji) jb ji⟩
      · exact ⟨z,⟨h.zero,.inr ⟨ji,rfl⟩⟩,fun _ u =>
          (u.2.resolve_left fun v => ji (fn.typed px v).1).2⟩)
  refine ⟨a,pa,h.relSub px.1 ?_⟩
  intro j b jb
  exact (p _ _).mpr ⟨h.natSub ni _ (fn.typed px jb).1,(fn.typed px jb).2,.inl jb⟩

theorem firstPlay (ft : fn T (hist w) (N w)) (py : play w y) :
    ∃ x, play w x ∧ followI w T x y w := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨x,px,r⟩ := h.graph w w (turn w T y) (by fm) (fun _ nj => h.turnUnique ft py nj)
  refine ⟨x,px,?_⟩
  intro i ni
  obtain ⟨b,jb⟩ := px.val ni
  obtain ⟨a,pa,sa,ab⟩ := ((r _ _).mp jb).2.2
  exact ⟨a,b,pa,sa,ab,jb⟩

theorem secondPlay (ft : fn T (hist w) (N w)) (px : play w x) :
    ∃ y, play w y ∧ followII w T x y w := by
  obtain ⟨y,⟨py,ry⟩,_⟩ := h.secondExists ft px
  refine ⟨y,py,?_⟩
  intro i ni
  obtain ⟨j,b,s,⟨a,pa,sa,ab⟩,ib⟩ := ry _ ni
  exact ⟨j,a,b,s,pa,sa,ab,ib⟩

theorem beforeI (ft : fn T (hist w) (N w)) (px : seq w i x) (ni : N w i)
    (fl : followI w T x y i) (pa : play w a) (pb : play w b)
    (v : followI w T a b w) (yb : sub y b) : sub x a := by
  apply h.relSub px.1
  intro j d jd
  have ji := (fn.typed px jd).1
  obtain ⟨u,r,pu,uy,ur,jr⟩ := fl _ ji
  obtain ⟨t,c,pt,tb,tc,jc⟩ := v _ (h.natSub ni j ji)
  have eq := h.seqSame pu pt pb (uy.trans yb) tb
  subst t
  have rc := ft.unique ur tc (ft.typed ur).1
  subst c
  have _ := fn.typed pa jc
  exact fn.unique px jr jd ji ▸ jc

theorem beforeII (ft : fn T (hist w) (N w)) (py : seq w i y) (ni : N w i)
    (fl : followII w T x y i) (pa : play w a) (pb : play w b)
    (v : followII w T a b w) (xa : sub x a) : sub y b := by
  apply h.relSub py.1
  intro j d jd
  have ji := (fn.typed py jd).1
  obtain ⟨k,u,r,jk,pu,ux,ur,jr⟩ := fl _ ji
  obtain ⟨l,t,c,jl,pt,ta,tc,jc⟩ := v _ (h.natSub ni j ji)
  have kl := h.uniqueSucc jk jl
  subst l
  have eq := h.seqSame pu pt pa (ux.trans xa) ta
  subst t
  have rc := ft.unique ur tc (ft.typed ur).1
  subst c
  have _ := fn.typed pb jc
  exact fn.unique py jr jd ji ▸ jc

theorem gameAD (ad : AD w) (U B A : V) :
    (∃ T, fn T (hist w) (N w) ∧ ∀ x y, play w x → play w y →
      followI w T x y w → wins z w U B A x y) ∨
    (∃ T, fn T (hist w) (N w) ∧ ∀ x y, play w x → play w y →
      followII w T x y w → ¬wins z w U B A x y) := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨H,hH⟩ := h.seqSet
  obtain ⟨D,rd,defn⟩ := h.relSet H H (wins z w U B A) (by fm)
  have legal : rel D (play w) (play w) := by
    intro p hp
    obtain ⟨x,y,hx,hy,o⟩ := rd _ hp
    exact ⟨x,y,(hH _).mp hx,(hH _).mp hy,o⟩
  rcases ad D legal with ⟨T,ft,win⟩|⟨T,ft,win⟩
  · exact .inl ⟨T,ft,fun x y px py fl => ((defn _ _).mp (win _ _ px py fl)).2.2⟩
  · exact .inr ⟨T,ft,fun x y px py fl u => win _ _ px py fl
      ((defn _ _).mpr ⟨(hH _).mpr px,(hH _).mpr py,u⟩)⟩
end ZF
end IU842
