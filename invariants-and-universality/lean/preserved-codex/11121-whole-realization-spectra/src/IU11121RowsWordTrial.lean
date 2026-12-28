import IU11121RowsLiveLabels
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

def FitsOutput (V : ZFCModel.{0}) (side : Bool) (s x y : V.obj) :=
  if side then ∀ i w, V.atPair s i w → V.app w (V.app x i) = V.app y i else x = x

def WordTrial (V : ZFCModel.{0}) (κ : Measured.Kind) (side : Bool)
    (Φ N p T r E a x y u b : V.obj) :=
  ∃ C, (∀ l, V.mem l V.omega → CutPass V κ Φ N p r C u b u l) ∧
    ∀ s, V.mem s T → Node V.toSets κ N s a → ¬V.mem s C →
      CanRead V κ Φ N p T E s x ∧ FitsOutput V side s x y

abbrev PassWord (V : ZFCModel.{0}) (κ : Measured.Kind) (side : Bool)
    (Φ N p T r E a x y : V.obj) :=
  WordTrial V κ side Φ N p T r E a x y V.one (16:Iℕ V).val

theorem dFitsOutput (std : StandardApp V) (side : Bool) (s x y : Nat) :
    V.D (fun z => FitsOutput V side (z s) (z x) (z y)) := by
  cases side
  · change V.D (fun z => z x = z x)
    sets16410
  · unfold FitsOutput
    simp only [ite_true]
    solveTree11121 std

theorem dWordTrial (std : StandardApp V) (κ : Measured.Kind) (side : Bool)
    (Φ N p T r E a x y u b : Nat) :
    V.D (fun z => WordTrial V κ side (z Φ) (z N) (z p) (z T) (z r) (z E) (z a) (z x) (z y) (z u) (z b)) := by
  unfold WordTrial
  repeat' first | apply dCutPass std | apply dCanRead std | apply dFitsOutput std | apply codeNode std |
    apply D.every | apply D.neg | apply D.imp | apply D.some | apply D.both | apply D.atom |
    apply liftatom | apply tOmega | apply tIndex

theorem ordinary_trial (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (cp : InternalTree.Condition V.toSets κ Φ N p)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    {k a : Iℕ V} (nd : Node V.toSets κ N r k.val)
    (large : 16 ≤ internalExp 2 k) (norm : MinNorm V p T (1:Iℕ V).val)
    (mass : Sustains V κ N p T r (1:Iℕ V).val (2:Iℕ V).val)
    (ka : k ≤ a) (fin : FiniteSet V X) (amp : AmpleWords V κ Φ N p E X) :
    ∃ G, V.sub G X ∧ number V X ≤ 8*number V G ∧
      ∀ x, V.mem x G → PassWord V κ false Φ N p T r E a.val x x := by
  obtain ⟨L,labels,ok⟩ := live_labels std sc cp tree fin amp a.val
  obtain ⟨B,sys,fail⟩ := plain_labels std sc (h:=a) labels
  obtain ⟨G,sub,sz,pass⟩ := many_survive std sc tree nd ka large norm mass sys
  refine ⟨G,sub,sz,?_⟩
  intro x mx
  refine ⟨_,pass _ mx,?_⟩
  intro s ms ns no
  exact ⟨ok _ _ ms (Classical.byContradiction fun bad => no (fail _ _ _ k.num (sub _ mx) ms ns bad)),rfl⟩

theorem graph_trial (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (cp : InternalTree.Condition V.toSets .star Φ N p)
    (tree : InternalTree.Tree V.toSets .star Φ N p T r)
    {k a : Iℕ V} (nd : Node V.toSets .star N r k.val)
    (large : 16 ≤ internalExp 2 k) (norm : MinNorm V p T (1:Iℕ V).val)
    (mass : Sustains V .star N p T r (1:Iℕ V).val (2:Iℕ V).val)
    (box : DigitBox V N a.val e f X) (ek : V.sub e k.val)
    (ka : k ≤ a) (sp : Space V a.val Y) (pr : V.Product X Y J)
    (fin : FiniteSet V X) (amp : AmpleWords V .star Φ N p E X) :
    ∃ G, V.sub G J ∧ number V J ≤ 8*(number V G * internalExp 2 k) ∧
      ∀ x y, V.mem (V.ordered x y) G → PassWord V .star true Φ N p T r E a.val x y := by
  obtain ⟨L,labels,ok⟩ := live_labels std sc cp tree fin amp a.val
  obtain ⟨B,ob⟩ := obstruction_rows std pr N T a.val a.val L
  obtain ⟨G,sub,sz,pass⟩ := graph_many std sc tree nd large norm mass box ek ka le_rfl sp pr labels ob
  refine ⟨G,sub,sz,?_⟩
  intro x y mxy
  obtain ⟨mx,my⟩ := split_member pr (sub _ mxy)
  refine ⟨_,pass _ mxy,?_⟩
  intro s ms ns no
  have good : ¬GraphFailure V N a.val a.val L V.empty x y s :=
    fun bad => no ((ob _ _ _ _ V.laws.infinity.1.1 mx my).mpr ⟨ms,bad⟩)
  refine ⟨ok _ _ ms (Classical.byContradiction fun bad => good (.inl ⟨ns,bad⟩)),?_⟩
  intro i w sw
  exact Classical.byContradiction fun bad => good (.inr
    ⟨i,w,(pair_domain (node_map sc ns) sw).1,fun _ m => (V.laws.empty_spec _ m).elim,sw,bad⟩)

end
end IU11121.Spectra.FreshRows
