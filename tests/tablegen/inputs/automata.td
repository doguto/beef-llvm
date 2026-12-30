// Part of beef-llvm, a modified version of the LLVM Project rewritten in Beef,
// under the Apache License v2.0 with LLVM Exceptions.
// See LICENSE for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Automata with one symbol, with several symbols of different types, and with a choice of states.
include "llvm/TableGen/Automaton.td"

class Letter;
def A : Letter;
def B : Letter;
def C : Letter;

class Step<bits<4> state, Letter letter> : Transition {
  let NewState{3-0} = state;
  Letter Read = letter;
}
def : Step<0b0001, A>;
def : Step<0b0010, B>;
def : Step<0b0100, C>;
def : Step<0b1011, C>;
def Letters : GenericAutomaton {
  let TransitionClass = "Step";
  let SymbolFields = ["Read"];
  string TypeOf_Read = "LetterKind";
}

class Pair<bits<3> state, Letter letter, string text, Letter last> : Transition {
  let NewState{2-0} = state;
  Letter First = letter;
  string Second = text;
  Letter Third = last;
}
def : Pair<0b001, A, "one", B>;
def : Pair<0b010, A, "two", C>;
def : Pair<0b110, B, "one", B>;
def : Pair<0b100, C, "a longer text", A>;
def Pairs : GenericAutomaton {
  let TransitionClass = "Pair";
  let SymbolFields = ["First", "Second", "Third"];
  string TypeOf_First = "LetterKind";
  string TypeOf_Third = "LetterKind";
}

// The same symbol leads to several states.
class Choice<bits<8> state, string unit> : Transition {
  let NewState{7-0} = state;
  string Unit = unit;
}
def : Choice<0b00000001, "Unit0">;
def : Choice<0b00000010, "Unit0">;
def : Choice<0b00000100, "Unit0">;
def : Choice<0b00010000, "Unit1">;
def : Choice<0b00100001, "Unit1">;
def : Choice<0b10000000, "Unit2">;
def : Choice<0b01000110, "Unit3">;
def Choices : GenericAutomaton {
  let TransitionClass = "Choice";
  let SymbolFields = ["Unit"];
}
