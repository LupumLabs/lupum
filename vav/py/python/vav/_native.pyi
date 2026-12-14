from typing import NoReturn, final

@final
class Program:
    """An admitted Boolean Rust function with inputs in declaration order."""

    def __new__(cls, _opaque: NoReturn, /) -> Program: ...
    @staticmethod
    def parse(source: str) -> Program:
        """Parse a complete Boolean Rust function subject to Vav's source limits."""
    @property
    def arity(self) -> int:
        """The number of declared Boolean inputs."""
    def __call__(self, *inputs: bool) -> bool:
        """Evaluate positional bools in declaration order."""
