import IU11122ClosedExtrema

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

def Bracket (V : ZFCModel.{0}) (T x a b : V.obj) :=
  V.mem a T ∧ V.mem b T ∧
    (∀ t, V.mem t T → V.sub t x → V.sub t a ∧ V.sub a x) ∧
    (∀ t, V.mem t T → V.sub x t → V.sub b t ∧ V.sub x b) ∧
    (a=b ∨ V.sub a x ∧ V.sub x b)

theorem dBracket (V : ZFCModel.{0}) (T x a b : Nat) :
    V.D (fun s => Bracket V (s T) (s x) (s a) (s b)) := by
  unfold Bracket
  repeat' first | apply D.sub | apply D.atom | apply D.equal | apply D.either | apply D.both | apply D.imp | apply D.every

theorem make_bracket (hs : ∀ z, V.mem z S ↔ SignedCut V z)
    (op : OpenOnLine V S w) (dif : Diff V.toSets S w T)
    (mx : V.mem x S) (mt : V.mem t T) : ∃ a b, Bracket V T x a b := by
  by_cases l : ∃ u, V.mem u T ∧ V.sub u x
  · obtain ⟨u,mu,su⟩ := l
    obtain ⟨a,ma,ax,all⟩ := left_edge hs op dif mx mu su
    by_cases r : ∃ v, V.mem v T ∧ V.sub x v
    · obtain ⟨v,mv,sv⟩ := r
      obtain ⟨b,mb,xb,all'⟩ := right_edge hs op dif mx mv sv
      exact ⟨_,_,ma,mb,fun _ m s => ⟨all _ m s,ax⟩,
        fun _ m s => ⟨all' _ m s,xb⟩,.inr ⟨ax,xb⟩⟩
    exact ⟨a,a,ma,ma,fun _ m s => ⟨all _ m s,ax⟩,fun _ m s => (r ⟨_,m,s⟩).elim,.inl rfl⟩
  have xt := (cut_total ((hs _).mp mx) ((hs _).mp ((dif _).mp mt).1)).resolve_right
    fun h => l ⟨_,mt,h⟩
  obtain ⟨b,mb,xb,all⟩ := right_edge hs op dif mx mt xt
  exact ⟨b,b,mb,mb,fun _ m s => (l ⟨_,m,s⟩).elim,fun _ m s => ⟨all _ m s,xb⟩,.inl rfl⟩

theorem Bracket.ordered (br : Bracket V T x a b) : V.sub a b := by
  rcases br.2.2.2.2 with rfl|⟨l,r⟩
  · exact fun _ m => m
  exact cut_chain l r

theorem Bracket.unique (cx : SignedCut V x) (ca : SignedCut V a) (h : Bracket V T x a b) (k : Bracket V T x u v) :
    a=u ∧ b=v := by
  have left (s : V.sub a x) : a=u := by
    obtain ⟨au,ux⟩ := k.2.2.1 _ h.1 s
    exact sub_eq (V:=V) au (h.2.2.1 _ k.1 ux).1
  have right (s : V.sub x b) : b=v := by
    obtain ⟨vb,xv⟩ := k.2.2.2.1 _ h.2.1 s
    exact sub_eq (V:=V) (h.2.2.2.1 _ k.2.1 xv).1 vb
  rcases h.2.2.2.2 with eq|⟨l,r⟩
  · rcases k.2.2.2.2 with eq'|⟨l,r⟩
    · by_cases le : V.sub a x
      · exact ⟨left le,eq.symm.trans ((left le).trans eq')⟩
      have sv : V.sub x b := eq ▸ (cut_total cx ca).resolve_right le
      exact ⟨eq.trans ((right sv).trans eq'.symm),right sv⟩
    exact ⟨left (h.2.2.1 _ k.1 l).2,right (h.2.2.2.1 _ k.2.1 r).2⟩
  exact ⟨left l,right r⟩

def SameGap (V : ZFCModel.{0}) (T x y : V.obj) :=
  ∀ t, V.mem t T → (V.sub t x ↔ V.sub t y) ∧ (V.sub x t ↔ V.sub y t)

theorem Bracket.move (h : Bracket V T x a b) (same : SameGap V T x y) : Bracket V T y a b := by
  have l := (same _ h.1).1.mp
  have r := (same _ h.2.1).2.mp
  refine ⟨h.1,h.2.1,?_,?_,h.2.2.2.2.imp_right fun p => ⟨l p.1,r p.2⟩⟩
  · intro t mt s
    have u := h.2.2.1 t mt ((same _ mt).1.mpr s)
    exact ⟨u.1,l u.2⟩
  intro t mt s
  have u := h.2.2.2.1 t mt ((same _ mt).2.mpr s)
  exact ⟨u.1,r u.2⟩

end
end IU11122
