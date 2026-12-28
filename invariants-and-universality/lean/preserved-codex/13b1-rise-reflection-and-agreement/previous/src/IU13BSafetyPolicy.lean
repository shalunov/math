import IU13BSafetyScreen

namespace IU13B.ModelBT.Wadge.Safety
open IU16410 IU16410.ZFCModel
variable {M : ZFCModel.{0}} {D E F G H I J R S T U A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1600000

def ShowBit (M : ZFCModel.{0}) (o z Y p f g A t : M.obj) :=
  ∃ i n a b c d w q, M.mem i o ∧ n = M.succ i ∧ Screen M i n a b c d t ∧
    Walk M o z Y p f g a w ∧ M.atPair w n q ∧ M.mem q A

theorem dShowBit (M : ZFCModel.{0}) (o z Y p f g A t : Nat) :
    M.D (fun s => ShowBit M (s o) (s z) (s Y) (s p) (s f) (s g) (s A) (s t)) := by
  unfold ShowBit Screen
  repeat first | apply dWalk | apply D.succEq | apply D.orderedEq | apply D.atPair |
    apply D.atom | apply D.sub | apply D.both | apply D.some

def Table (M : ZFCModel.{0}) (Y p f g A S : M.obj) :=
  ∀ t, M.mem t S ↔ ShowBit M M.omega M.empty Y p f g A t

theorem table (M : ZFCModel.{0}) (Y p f g A : M.obj) : ∃ S, Table M Y p f g A S := by
  obtain ⟨T,_,s⟩ := boards M True
  obtain ⟨S,h⟩ := M.cut T (push M.omega (push M.empty (push Y (push p (push f (push g (M.env A)))))))
    _ (dShowBit M 1 2 3 4 5 6 7 0)
  refine ⟨S,fun t => (h _).trans ⟨And.right,fun u => ⟨s _ ?_,u⟩⟩⟩
  obtain ⟨i,n,a,b,c,d,_,_,hi,hj,k,_⟩ := u
  exact ⟨i,n,a,b,c,d,hi,.inl ⟨trivial,hj⟩,k⟩

theorem Table.legal (h : Table M Y p f g A S) : token M M.omega S True := by
  apply shape_iff.mpr
  intro t ht
  obtain ⟨i,n,a,b,c,d,_,_,hi,hj,k,_⟩ := (h _).mp ht
  exact ⟨i,n,a,b,c,d,hi,.inl ⟨trivial,hj⟩,k⟩

theorem Table.mono (h : Table M Y p f g A S) (k : Table M Y p f g B T) (s : M.sub A B) :
    M.sub S T := by
  intro t ht
  obtain ⟨i,n,a,b,c,d,w,q,hi,hj,l,r,u,v⟩ := (h _).mp ht
  exact (k _).mpr ⟨i,n,a,b,c,d,w,q,hi,hj,l,r,u,s _ v⟩

theorem Table.read (mf : M.Map f Y Y) (mg : M.Map g Y Y) (hp : M.mem p Y)
    (h : Table M Y p f g A S) (hi : M.mem i M.omega)
    (l : Walk M M.omega M.empty Y p f g x w) (su : M.sub u e) (sv : M.sub v e) :
    playBit M S i (M.succ i) x e u v ↔ M.mem (M.app w (M.succ i)) A := by
  have hn := M.laws.infinity.1.2 _ hi
  obtain ⟨z,t⟩ := view_exists hi hn x e u v
  rw [at_view S t,h]
  obtain ⟨a,b,c,d,_,_,_,pa,pb,pc,pd,rfl,rfl,rfl,rfl⟩ := t
  have ax : same M (M.succ i) x a :=
    fun j hj => ((pa j).trans (and_iff_right hj)).symm
  constructor
  · rintro ⟨j,_,a',b',c',d',w',q,_,rfl,⟨_,_,_,_,_,_,_,rfl,rfl,rfl,y⟩,l',e',v'⟩
    obtain ⟨rfl,m⟩ := ordered_inj (M := M) y
    obtain ⟨rfl,_⟩ := ordered_inj (M := M) (ordered_inj (M := M) m).1
    rwa [walk_local mf mg l l' hn ax,map_at l'.1 e']
  intro v'
  obtain ⟨w',r⟩ := walk mf mg hp a
  rw [walk_local mf mg l r hn ax] at v'
  refine ⟨i,_,a,b,c,d,w',_,hi,rfl,⟨fun _ m => ((pa _).mp m).1,
    fun _ m => ((pb _).mp m).1,?_,?_,_,_,_,rfl,rfl,rfl,rfl⟩,r,(r.1.2 _ hn).2,v'⟩
  · intro y hy
    exact (pb _).mpr (((pc _).mp hy).imp id (su _))
  intro y hy
  exact (pb _).mpr (((pd _).mp hy).imp id (sv _))

end IU13B.ModelBT.Wadge.Safety
